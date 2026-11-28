"""Generate Lean certificates from the degree-32 image tables."""
from collections import deque
import base64
import csv
import json
from pathlib import Path
from functools import reduce
from math import gcd, lcm

ROOT = Path(__file__).resolve().parent


def cycles(p):
    result, seen = [], set()
    for x in range(32):
        if x in seen:
            continue
        l = []
        while x not in seen:
            seen.add(x)
            l.append(x)
            x = p[x]
        assert x == l[0]
        if len(l) > 1:
            result.append(l)
    return result


def lean_list(items):
    return "[" + ",".join(map(str, items)) + "]"


def shape(p):
    ls = [len(i) for i in cycles(p)]
    return sorted([1] * (32 - sum(ls)) + ls)


def signature(w):
    return w["fix2"], w["fix3"], tuple(w["third"])


def certificate(w):
    f, g, third = signature(w)
    b = w["b"]
    assert len(b) == 32 and sorted(b) == list(range(32))
    a = [x ^ 1 if x < 32 - f else x for x in range(32)]
    c = [None] * 32
    for x in range(32):
        c[a[b[x]]] = x
    assert shape(a) == [1]*f + [2]*((32-f)//2)
    assert shape(b) == [1]*g + [3]*((32-g)//3)
    assert shape(c) == list(third)
    visited, frontier, witness = {0}, deque([0]), []
    while frontier:
        x = frontier.popleft()
        for tag, generator in [(0, a), (32, b)]:
            y = generator[x]
            if y not in visited:
                visited.add(y)
                frontier.append(y)
                witness.append(tag+x)
    assert len(visited) == 32
    code = sum(y << (5*i) for i, y in enumerate(b))
    blocks = [lean_list(lean_list(l) for l in cycles(perm)) for perm in (a,b,c)]
    return (
        f"⟨⟨{f},{g},{lean_list(third)}⟩,{code},\n  "
        + ",\n  ".join(blocks + [lean_list(witness)]) + "⟩"
    )


def parts(slots, n, lo):
    if not slots:
        if n == 0:
            yield ()
        return
    for i in range(lo, n//slots+1):
        for rest in parts(slots-1,n-i,i):
            yield (i,)+rest


def write_source(path, content):
    if not path.exists() or path.read_text(encoding="utf-8") != content:
        path.write_text(content,encoding="utf-8")


def load_input(path):
    if path.suffix.lower() != ".tsv":
        return json.loads(path.read_text(encoding="utf-8"))
    ws=[]
    with path.open(encoding="utf-8-sig",newline="") as source:
        for row in csv.DictReader(source,delimiter="\t"):
            third=list(map(int,row["third"].split()))
            if int(row["d"])==32:
                ws.append(dict(fix2=int(row["fix2"]),fix3=int(row["fix3"]),third=third,
                               b=list(base64.b64decode(row["b_base64"],validate=True))))
    return ws


def generate_all(ws, chunk, output=ROOT):
    output.mkdir(parents=True,exist_ok=True)
    if any(isinstance(x,bool) or not isinstance(x,int) or not 0<=x<32 for w in ws for x in w["b"]):
        raise ValueError("Every image must be a zero-based degree-32 sheet number")
    if len({signature(w) for w in ws}) != len(ws):
        raise ValueError("Duplicate passport")
    by_key = {signature(w): certificate(w) for w in ws}
    expected = [(f,g,c) for f,g,k in [(2,2,3),(2,2,5),(2,5,3),(4,2,4),(6,2,3),(4,2,2),(4,5,2),(8,2,2)]
                for c in parts(k,32,1) if reduce(gcd,c,0)==1 and lcm(*c)!=6]
    if len(expected) != 874 or set(expected) != set(by_key):
        raise ValueError("Input keys differ from the independent 874-key enumeration")
    batches=[]
    for offset in range(0,len(expected),chunk):
        num=len(batches)
        name=f"Batch{num:02d}"
        batches.append(name)
        keys=expected[offset:offset+chunk]
        text="import Verifier\n\nnamespace Zieve32\n\n"
        for j,key in enumerate(keys):
            text+=f"private def w{j} : Certificate := {by_key[key]}\n\n"
        text+=f"def {name} : List Certificate := {lean_list('w'+str(j) for j in range(len(keys)))}\n\n"
        text+=(f"set_option maxRecDepth 80000 in\nset_option maxHeartbeats 0 in\n"
               f"theorem valid{name} : ∀ w ∈ {name}, Valid w := by decide +kernel\n\n")
        write_source(output/(name+".lean"),text+"end Zieve32\n")
    prefix="import Normalization\n"+''.join(f"import {b}\n" for b in batches)
    text=prefix+"\nnamespace Zieve32\n\n"
    text+=f"def batches : List (List Certificate) := {lean_list(batches)}\n\n"
    text+="def verifiedKeys : List Passport := batches.flatten.map Certificate.passport\n\n"
    text+=("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
           "theorem keys_exact : verifiedKeys = allPassports := by decide +kernel\n\n"
           "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
           "theorem number_of_passports : allPassports.length = 874 := by decide +kernel\n\n"
           "theorem degree32_realization (p : Passport) (h : Admissible p) : Realized p := by\n"
           "  have hm := admissible_mem h\n  rw [← keys_exact] at hm\n"
           "  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm\n  apply realized_of_valid\n"
           "  obtain ⟨b,hb,hw⟩ := List.mem_flatten.mp hw\n"
           "  simp only [batches,List.mem_cons,List.not_mem_nil,or_false] at hb\n"
           "  rcases hb with "+" | ".join("rfl" for _ in batches)+"\n"
           +''.join(f"  · exact valid{b} _ hw\n" for b in batches))
    text+="""
private instance (p : Passport) : Decidable (Admissible p) := by
  unfold Admissible
  infer_instance
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allPassports_admissible : ∀ p ∈ allPassports, Admissible p := by decide +kernel

theorem mem_allPassports_iff {p : Passport} : p ∈ allPassports ↔ Admissible p :=
  ⟨allPassports_admissible p, admissible_mem⟩

private def key (p : Passport) : ℕ :=
  profiles.idxOf (p.fix2,p.fix3,p.third.length) * 64^5 + p.third.foldl (fun n j => n*64+j) 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ascending_keys : (allPassports.map key).IsChain (· < ·) := by decide +kernel

theorem distinct_passports : allPassports.Nodup :=
  (List.isChain_iff_pairwise.mp ascending_keys).nodup.of_map

theorem number_of_distinct_passports : allPassports.toFinset.card = 874 := by
  rw [List.toFinset_card_of_nodup distinct_passports,number_of_passports]

/-- The source theorem restricted to degree 32 and first two orders 2 and 3. -/
theorem three_branch_degree32 {a b c : Multiset ℕ}
    (ha : Branch a) (hb : Branch b) (hc : Branch c)
    (hA : a.lcm = 2) (hB : b.lcm = 3)
    (hrh : ∃ h : ℕ, (32-a.card)+(32-b.card)+(32-c.card) = 2*(32+h-1))
    (horb : (1-1/(a.lcm : ℚ))+(1-1/(b.lcm : ℚ))+(1-1/(c.lcm : ℚ)) ≠ 2) :
    ∃ x y z : Perm, fullType x = a ∧ fullType y = b ∧ fullType z = c ∧
      x*y*z = 1 ∧ Transitive x y z := by
  obtain ⟨p,hp,ha',hb',hc'⟩ := normalize ha hb hc hA hB hrh horb
  obtain ⟨x,y,z,hx,hy,hz,hprod,htrans⟩ := degree32_realization p hp
  exact ⟨x,y,z,hx.trans ha',hy.trans hb',hz.trans hc',hprod,htrans⟩

end Zieve32
"""
    write_source(output/"AllWitnesses.lean",text)
    print(f"Generated {len(batches)} batches for all {len(expected)} exact passports.")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("--input", type=Path, default=ROOT/"witnesses.json")
    parser.add_argument("--test-count", type=int, default=1)
    parser.add_argument("--all", action="store_true")
    parser.add_argument("--chunk", type=int, default=50)
    parser.add_argument("--output",type=Path,default=ROOT)
    args = parser.parse_args()
    ws = load_input(args.input)
    assert len({signature(w) for w in ws}) == len(ws)
    if args.all:
        generate_all(ws,args.chunk,args.output)
        raise SystemExit()
    rows = [certificate(w) for w in ws]
    s = "import Verifier\n\nnamespace Zieve32\n"
    for i,row in enumerate(rows[:args.test_count]):
        s += f"def w{i} : Certificate := {row}\n\n"
        s += (f"set_option maxRecDepth 40000 in\nset_option maxHeartbeats 0 in\n"
              f"theorem v{i} : Valid w{i} := by decide +kernel\n\n")
    s += "end Zieve32\n"
    (ROOT/"TestRows.lean").write_text(s,encoding="utf-8")
    print(f"Validated {len(rows)} source witnesses and generated {args.test_count} test rows.")
