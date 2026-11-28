import Verifier

namespace Zieve32

/-- Sorted partitions of a fixed sum into exactly k parts, each at least lo. -/
def parts : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | k+1, n, lo => ((List.range (n+1)).filter (lo ≤ ·)).flatMap fun a =>
      (parts k (n-a) a).map (a :: ·)

theorem mem_parts {l : List ℕ} {lo : ℕ} (hs : l.Pairwise (· ≤ ·))
    (hl : ∀ a ∈ l, lo ≤ a) : l ∈ parts l.length l.sum lo := by
  induction l generalizing lo with
  | nil => simp [parts]
  | cons a l ih =>
    obtain ⟨ha,htail⟩ := List.pairwise_cons.mp hs
    simp only [List.length_cons,List.sum_cons,parts,List.mem_flatMap,
      List.mem_filter,List.mem_range,List.mem_map,decide_eq_true_eq]
    refine ⟨a,⟨by omega, hl a (by simp)⟩,l,?_,rfl⟩
    simpa using ih htail ha

def profiles : List (ℕ × ℕ × ℕ) :=
  [(2,2,3),(2,2,5),(2,5,3),(4,2,4),(6,2,3),(4,2,2),(4,5,2),(8,2,2)]

/-- For these first two orders, gcd one requires both fixed point counts
to be positive. Riemann--Hurwitz says the total defect is even and at least 62. -/
def ProfileOK (f g k : ℕ) : Prop :=
  0 < f ∧ f < 32 ∧ f % 2 = 0 ∧
  0 < g ∧ g < 32 ∧ g % 3 = 2 ∧ 2 ≤ k ∧ k ≤ 32 ∧
  let defect := (32-f)/2 + 2*((32-g)/3) + (32-k)
  62 ≤ defect ∧ defect % 2 = 0

instance (f g k : ℕ) : Decidable (ProfileOK f g k) := by
  unfold ProfileOK
  infer_instance

theorem mem_profiles {f g k : ℕ} (h : ProfileOK f g k) : (f,g,k) ∈ profiles := by
  have hf := h.2.1
  have hg := h.2.2.2.2.1
  have hk := h.2.2.2.2.2.2.2.1
  have check : ∀ i j k' : Fin 33, ProfileOK i j k' →
      (i.val,j.val,k'.val) ∈ profiles := by decide +kernel
  exact check ⟨f,by omega⟩ ⟨g,by omega⟩ ⟨k,by omega⟩ h

/-- 1/2+1/3+1/lcm=1 is exactly the excluded lcm 6. -/
def thirdOK (l : List ℕ) : Bool :=
  l.foldr Nat.gcd 0 == 1 && l.foldr Nat.lcm 1 != 6

def Admissible (p : Passport) : Prop :=
  ProfileOK p.fix2 p.fix3 p.third.length ∧ p.third.sum = 32 ∧
  p.third.Pairwise (· ≤ ·) ∧ (∀ a ∈ p.third, 1 ≤ a) ∧ thirdOK p.third = true

def allPassports : List Passport :=
  profiles.flatMap fun (f,g,k) => ((parts k 32 1).filter thirdOK).map (Passport.mk f g)

theorem admissible_mem {p : Passport} (h : Admissible p) : p ∈ allPassports := by
  obtain ⟨hprofile,hsum,hs,hpos,hc⟩ := h
  apply List.mem_flatMap.mpr
  refine ⟨(p.fix2,p.fix3,p.third.length),mem_profiles hprofile,?_⟩
  apply List.mem_map.mpr
  exact ⟨p.third,List.mem_filter.mpr ⟨hsum ▸ mem_parts hs hpos,hc⟩,rfl⟩

end Zieve32
