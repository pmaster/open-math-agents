import Enumeration
import Mathlib.Algebra.GCDMonoid.Multiset
import Mathlib.Data.Multiset.Sort

namespace Zieve32

/-- The original three-branch problem's branch hypotheses at degree 32. -/
def Branch (m : Multiset ℕ) : Prop :=
  (∀ j ∈ m, 0 < j) ∧ m.sum = 32 ∧ (∃ j ∈ m, 1 < j) ∧ m.gcd = 1

private lemma decompose {q : ℕ} (m : Multiset ℕ) (h : ∀ i ∈ m, i=1 ∨ i=q) :
    ∃ k f : ℕ, m = Multiset.replicate k q + Multiset.replicate f 1 := by
  induction m using Multiset.induction with
  | empty => exact ⟨0,0,by simp⟩
  | cons a m ih =>
    obtain ⟨k,f,hm⟩ := ih (fun i hi => h i (Multiset.mem_cons_of_mem hi))
    rcases h a (Multiset.mem_cons_self _ _) with rfl | rfl
    · exact ⟨k,f+1,by simp [hm,Multiset.replicate_succ]⟩
    · exact ⟨k+1,f,by simp [hm,Multiset.replicate_succ]⟩

private lemma prime_shape {q : ℕ} (hq : q.Prime) (m : Multiset ℕ) (hm : Branch m)
    (hl : m.lcm = q) :
    ∃ k f : ℕ, 0 < k ∧ 0 < f ∧ k*q+f = 32 ∧
      m = Multiset.replicate k q + Multiset.replicate f 1 := by
  have he (j) (hj : j ∈ m) : j = 1 ∨ j = q :=
    (Nat.dvd_prime hq).mp (hl ▸ Multiset.dvd_lcm hj)
  obtain ⟨k,f,hpart⟩ := decompose m he
  have hkp : 0 < k := by
    by_contra! h
    have hz : k=0 := by omega
    obtain ⟨j,hj,hj1⟩ := hm.2.2.1
    rw [hpart,hz,Multiset.replicate_zero,zero_add] at hj
    have := Multiset.eq_of_mem_replicate hj
    omega
  have hfp : 0 < f := by
    by_contra! h
    have hz : f=0 := by omega
    have hd : q ∣ m.gcd := Multiset.dvd_gcd.mpr (by
      intro j hj
      rw [hpart,hz,Multiset.replicate_zero,add_zero] at hj
      rw [Multiset.eq_of_mem_replicate hj])
    rw [hm.2.2.2] at hd
    exact hq.not_dvd_one hd
  refine ⟨k,f,hkp,hfp,?_,hpart⟩
  simpa [hpart, Nat.nsmul_eq_mul] using hm.2.1

private lemma card_le_sum {s : Multiset ℕ} (h : ∀ a ∈ s, 0 < a) : s.card ≤ s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have ht := ih (fun j hj => h j (Multiset.mem_cons_of_mem hj))
    simp only [Multiset.card_cons,Multiset.sum_cons]
    omega

/-- Every degree-32 instance satisfying the original arithmetic hypotheses
and having first two least common multiples 2 and 3 occurs in the enumeration. -/
theorem normalize {a b c : Multiset ℕ} (ha : Branch a) (hb : Branch b) (hc : Branch c)
    (horderA : a.lcm = 2) (horderB : b.lcm = 3)
    (hrh : ∃ h : ℕ, (32-a.card)+(32-b.card)+(32-c.card) = 2*(32+h-1))
    (horb : (1-1/(a.lcm : ℚ))+(1-1/(b.lcm : ℚ))+(1-1/(c.lcm : ℚ)) ≠ 2) :
    ∃ p : Passport, Admissible p ∧ primary 2 p.fix2 = a ∧ primary 3 p.fix3 = b ∧
      (p.third : Multiset ℕ) = c := by
  obtain ⟨k,f,hk,hf,h32a,hA⟩ := prime_shape Nat.prime_two a ha horderA
  obtain ⟨j,g,hj,hg,h32b,hB⟩ := prime_shape Nat.prime_three b hb horderB
  let l := c.sort (· ≤ ·)
  have hcast : (l : Multiset ℕ) = c := c.sort_eq _
  have hlen' : l.length = c.card := c.length_sort _
  have hlen : 2 ≤ c.card := by
    by_contra! hsmall
    have hsum := hc.2.1
    have hne : c ≠ 0 := by rintro rfl; simp at hsum
    have hp := Multiset.card_pos.mpr hne
    obtain ⟨n,rfl⟩ := Multiset.card_eq_one.mp (show c.card = 1 by omega)
    have hone := hc.2.2.2
    simp at hone hsum
    omega
  have hbound : c.card ≤ 32 := hc.2.1 ▸ card_le_sum hc.1
  have hnot : c.lcm ≠ 6 := fun h => horb (by norm_num [horderA,horderB,h])
  have hlcm : l.foldr Nat.lcm 1 = c.lcm := by
    rw [← hcast]; rfl
  have hgcd : l.foldr Nat.gcd 0 = c.gcd := by
    rw [← hcast]; rfl
  obtain ⟨h,he⟩ := hrh
  simp only [hA,hB,Multiset.card_add,Multiset.card_replicate] at he
  refine ⟨⟨f,g,l⟩,?_,?_,?_,hcast⟩
  · change ProfileOK f g l.length ∧ _
    refine ⟨?_,?_,c.pairwise_sort _,?_,?_⟩
    · unfold ProfileOK
      rw [hlen']
      dsimp only
      omega
    · have := congrArg Multiset.sum hcast
      simpa [hc.2.1] using this
    · intro i hi
      exact hc.1 i (hcast ▸ (show i ∈ (l : Multiset ℕ) from hi))
    · simp [thirdOK,hgcd,hlcm,hc.2.2.2,hnot]
  · change primary 2 f = a
    rw [primary,hA,show (32-f)/2 = k by omega]
  · change primary 3 g = b
    rw [primary,hB,show (32-g)/3 = j by omega]

end Zieve32
