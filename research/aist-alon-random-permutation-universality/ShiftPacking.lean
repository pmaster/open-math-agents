import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Finite translation and packing lemmas used in the random-universality argument. -/

namespace RandomUniversality

open Finset

attribute [local instance] Classical.propDecidable

/-- Two translations of a fixed footprint use a common cell. -/
def Overlap {G : Type*} [AddCommGroup G] (S : Finset G) (u v : G) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, u + a = v + b

theorem overlap_symm {G : Type*} [AddCommGroup G] {S : Finset G} {u v : G}
    (h : Overlap S u v) : Overlap S v u := by
  obtain ⟨a, ha, b, hb, hab⟩ := h
  exact ⟨b, hb, a, ha, hab.symm⟩

/-- For any fixed placement, at most |S|² other translations meet its footprint. -/
theorem count_overlapping {G : Type*} [AddCommGroup G] (S V : Finset G) (u : G) :
    (V.filter (fun v => ∃ p ∈ S ×ˢ S, v = u + p.1 - p.2)).card ≤ S.card * S.card := by
  classical
  let f : G × G → G := fun p => u + p.1 - p.2
  have sub : V.filter (fun v => ∃ p ∈ S ×ˢ S, v = u + p.1 - p.2) ⊆
      (S ×ˢ S).image f := by
    intro v hv
    obtain ⟨p, hp, hvp⟩ := (mem_filter.mp hv).2
    exact mem_image.mpr ⟨p, hp, hvp.symm⟩
  calc
    _ ≤ ((S ×ˢ S).image f).card := card_le_card sub
    _ ≤ (S ×ˢ S).card := card_image_le
    _ = _ := card_product _ _

theorem overlap_iff_difference {G : Type*} [AddCommGroup G] {S : Finset G} {u v : G} :
    Overlap S u v ↔ ∃ p ∈ S ×ˢ S, v = u + p.1 - p.2 := by
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, (eq_sub_iff_add_eq.mpr h.symm)⟩
  · rintro ⟨⟨a,b⟩, hp, he⟩
    exact ⟨a, (mem_product.mp hp).1, b, (mem_product.mp hp).2,
      (eq_sub_iff_add_eq.mp he).symm⟩

/-- A maximal set of disjoint translates covers all candidates by conflict neighborhoods. -/
theorem pack {G : Type*} [AddCommGroup G] (S V : Finset G) :
    ∃ I ⊆ V, (∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ Overlap S u v) ∧
      V.card ≤ I.card * (S.card * S.card + 1) := by
  classical
  let P := fun I : Finset G => ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ Overlap S u v
  let choices := V.powerset.filter P
  have h0 : ∅ ∈ choices := by simp [choices, P]
  obtain ⟨I, hI, hmax⟩ := exists_max_image choices Finset.card ⟨_,h0⟩
  obtain ⟨hsub, hind⟩ := mem_filter.mp hI
  refine ⟨I, mem_powerset.mp hsub, hind, ?_⟩
  let N := fun u : G => insert u (V.filter fun v => ∃ p ∈ S ×ˢ S, v = u + p.1 - p.2)
  have cover : V ⊆ I.biUnion N := by
    intro v hv
    by_contra h
    have hfree : ∀ u ∈ I, v ∉ N u := fun u hu hn => h (mem_biUnion.mpr ⟨u,hu,hn⟩)
    have hvI : v ∉ I := fun hvI => hfree v hvI (mem_insert_self _ _)
    have hsep (u : G) (hu : u ∈ I) : ¬ Overlap S u v :=
      fun hov => hfree u hu (mem_insert_of_mem (mem_filter.mpr ⟨hv,overlap_iff_difference.mp hov⟩))
    have hi : P (insert v I) := by
      intro a ha b hb hab
      by_cases ea : a = v
      · subst a
        have hbI := (mem_insert.mp hb).resolve_left (Ne.symm hab)
        exact fun hh => hsep b hbI (overlap_symm hh)
      · have haI := (mem_insert.mp ha).resolve_left ea
        by_cases eb : b = v
        · subst b
          exact hsep a haI
        · exact hind a haI b ((mem_insert.mp hb).resolve_left eb) hab
    have hx : insert v I ∈ choices := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hv (mem_powerset.mp hsub)), hi⟩
    have hn := hmax (insert v I) hx
    simp [card_insert_of_notMem hvI] at hn
  calc
    V.card ≤ (I.biUnion N).card := card_le_card cover
    _ ≤ ∑ u ∈ I, (N u).card := card_biUnion_le
    _ ≤ ∑ _u ∈ I, (S.card * S.card + 1) := by
      apply Finset.sum_le_sum
      intro u _
      exact (card_insert_le _ _).trans (Nat.add_le_add_right (count_overlapping S V u) 1)
    _ = _ := by simp

/-- One placement works for every chunk when their total failure budget is smaller
than the number of available placements. -/
theorem common_shift {ι α : Type*} [DecidableEq α] (chunks : Finset ι) (shifts : Finset α)
    (bad : ι → Finset α) (budget : ∑ i ∈ chunks, (bad i).card < shifts.card) :
    ∃ v ∈ shifts, ∀ i ∈ chunks, v ∉ bad i := by
  obtain ⟨v, hv, hfree⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (card_biUnion_le (s := chunks) (t := bad)) budget)
  exact ⟨v,hv,fun i hi hm => hfree (mem_biUnion.mpr ⟨i,hi,hm⟩)⟩

#print axioms pack
#print axioms common_shift

end RandomUniversality
