import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
import Mathlib.Algebra.Group.Subgroup.Basic

/-! # Degree-32 permutation certificates for three-branch passports -/

namespace Zieve32

abbrev Sheet := Fin 32
abbrev Perm := Equiv.Perm Sheet
abbrev Cycles := List (List Sheet)
abbrev Step := Fin 64

/-- The images of 0 through 31 occupy consecutive five-bit fields. -/
def image (table : ℕ) (i : Sheet) : Sheet :=
  Fin.ofNat 32 (table >>> (5 * i.val))

def paired (fix : ℕ) (i : Sheet) : Sheet :=
  if i.val < 32 - fix then Fin.ofNat 32 (i.val ^^^ 1) else i

def perm (cs : Cycles) : Perm := (cs.map List.formPerm).prod

def shape (cs : Cycles) : Multiset ℕ :=
  let lengths : Multiset ℕ := cs.map List.length
  lengths + Multiset.replicate (32 - lengths.sum) 1

def fullType (p : Perm) : Multiset ℕ :=
  p.cycleType + Multiset.replicate (32 - p.cycleType.sum) 1

def GoodCycles (cs : Cycles) : Prop :=
  cs.flatten.Nodup ∧ (∀ l ∈ cs, 2 ≤ l.length)

instance (cs : Cycles) : Decidable (GoodCycles cs) := by
  unfold GoodCycles
  infer_instance

theorem fullType_perm {cs : Cycles} (hc : GoodCycles cs) : fullType (perm cs) = shape cs := by
  obtain ⟨hnodup,hdisj⟩ := List.nodup_flatten.mp hc.1
  have htype : (perm cs).cycleType = (cs.map List.length : List ℕ) := by
    unfold perm
    rw [Equiv.Perm.cycleType_eq (cs.map List.formPerm) rfl]
    · apply congrArg (fun l : List ℕ => (l : Multiset ℕ))
      rw [List.map_map]
      apply List.map_congr_left
      intro l hl
      have hn := hnodup l hl
      have hlen := hc.2 l hl
      simp only [Function.comp_apply]
      rw [List.support_formPerm_of_nodup l hn (by rintro x rfl; simp at hlen),
        List.toFinset_card_of_nodup hn]
    · simpa using fun l hl => List.isCycle_formPerm (hnodup l hl) (hc.2 l hl)
    · rw [List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ hdisj
      intro u v hu hv huv
      exact (List.formPerm_disjoint_iff (hnodup u hu) (hnodup v hv)
        (hc.2 u hu) (hc.2 v hv)).mpr huv
  simp only [fullType, shape, htype]

structure Passport where
  fix2 : ℕ
  fix3 : ℕ
  third : List ℕ
  deriving DecidableEq, Repr

def primary (order fix : ℕ) : Multiset ℕ :=
  Multiset.replicate ((32-fix)/order) order + Multiset.replicate fix 1

def Transitive (a b c : Perm) : Prop :=
  ∀ i j : Sheet, ∃ g ∈ Subgroup.closure ({a,b,c} : Set Perm), g i = j

def Realized (p : Passport) : Prop :=
  ∃ a b c : Perm, fullType a = primary 2 p.fix2 ∧ fullType b = primary 3 p.fix3 ∧
    fullType c = (p.third : Multiset ℕ) ∧ a*b*c = 1 ∧ Transitive a b c

/-- A step records its source sheet modulo 32 and uses generator a below 32,
or generator b above it. A step from an unreached sheet adds nothing. -/
def grow (a b : Sheet → Sheet) (seen : Finset Sheet) (edge : Step) : Finset Sheet :=
  let i := Fin.ofNat 32 edge.val
  if i ∈ seen then insert (if edge.val < 32 then a i else b i) seen else seen

def flood (a b : Sheet → Sheet) (trace : List Step) : Finset Sheet :=
  trace.foldl (grow a b) {0}

theorem transitive_of_flood {a b c : Perm} {fa fb : Sheet → Sheet}
    (ha : ∀ i, a i = fa i) (hb : ∀ i, b i = fb i)
    (trace : List Step) (hfull : (flood fa fb trace).card = 32) : Transitive a b c := by
  let H := Subgroup.closure ({a,b,c} : Set Perm)
  let R := fun i : Sheet => ∃ g ∈ H, g 0 = i
  have hA : a ∈ H := Subgroup.subset_closure (by simp)
  have hB : b ∈ H := Subgroup.subset_closure (by simp)
  have step (seen : Finset Sheet) (h : ∀ i ∈ seen, R i) (e : Step) :
      ∀ i ∈ grow fa fb seen e, R i := by
    unfold grow
    dsimp only
    split_ifs with hg he
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · obtain ⟨g,hg',h0⟩ := h _ hg
        exact ⟨a*g,H.mul_mem hA hg',by simp [Equiv.Perm.mul_apply,h0,ha]⟩
      · exact h _ hi
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · obtain ⟨g,hg',h0⟩ := h _ hg
        exact ⟨b*g,H.mul_mem hB hg',by simp [Equiv.Perm.mul_apply,h0,hb]⟩
      · exact h _ hi
    · exact h
  have inductionStep (s : List Step) (seen : Finset Sheet) (h : ∀ i ∈ seen, R i) :
      ∀ i ∈ s.foldl (grow fa fb) seen, R i := by
    induction s generalizing seen with
    | nil => exact h
    | cons e es ih => exact ih _ (step seen h e)
  have hbase : ∀ i ∈ ({0} : Finset Sheet), R i := by
    intro i hi
    obtain rfl := Finset.mem_singleton.mp hi
    exact ⟨1,H.one_mem,rfl⟩
  have reached (i : Sheet) : R i :=
    inductionStep trace _ hbase i (by
      change i ∈ flood fa fb trace
      rw [Finset.eq_univ_of_card (flood fa fb trace) (by simpa using hfull)]
      exact Finset.mem_univ _)
  intro i j
  obtain ⟨g,hg,rfl⟩ := reached i
  obtain ⟨h,hh,rfl⟩ := reached j
  exact ⟨h*g⁻¹,H.mul_mem hh (H.inv_mem hg),by simp [Equiv.Perm.mul_apply]⟩

structure Certificate where
  passport : Passport
  bImages : ℕ
  aCycles : Cycles
  bCycles : Cycles
  cCycles : Cycles
  trace : List Step

def Valid (w : Certificate) : Prop :=
  GoodCycles w.aCycles ∧ GoodCycles w.bCycles ∧ GoodCycles w.cCycles ∧
  shape w.aCycles = primary 2 w.passport.fix2 ∧
  shape w.bCycles = primary 3 w.passport.fix3 ∧
  shape w.cCycles = (w.passport.third : Multiset ℕ) ∧
  (∀ i, perm w.aCycles i = paired w.passport.fix2 i) ∧
  (∀ i, perm w.bCycles i = image w.bImages i) ∧
  (∀ i, paired w.passport.fix2 (image w.bImages (perm w.cCycles i)) = i) ∧
  (flood (paired w.passport.fix2) (image w.bImages) w.trace).card = 32

instance (w : Certificate) : Decidable (Valid w) := by unfold Valid; infer_instance

theorem realized_of_valid {w : Certificate} (hw : Valid w) : Realized w.passport := by
  obtain ⟨hA,hB,hC,ha,hb,hc,fa,fb,hprod,htrans⟩ := hw
  refine ⟨perm w.aCycles,perm w.bCycles,perm w.cCycles,(fullType_perm hA).trans ha,
    (fullType_perm hB).trans hb,(fullType_perm hC).trans hc,?_,transitive_of_flood fa fb _ htrans⟩
  apply Equiv.ext
  intro i
  simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, fa, fb] using hprod i

end Zieve32
