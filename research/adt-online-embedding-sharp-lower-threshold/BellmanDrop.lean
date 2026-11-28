import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! A bound for the positive one-observation Bellman drop at any interior cut. -/

open MeasureTheory Set

namespace OnlineEmbedding

noncomputable def gain (F a b x : ℝ) := max (F - (a / x + b / (1 - x))) 0

/-- An area-one Bellman gain function has height at most twice the square root
of the parent cost, uniformly in both child costs and the position of the cut. -/
theorem peak {F a b t : ℝ} (hF : 0 < F) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 < t) (ht' : t < 1)
    (integrable : IntervalIntegrable (gain F a b) volume 0 1)
    (area : (∫ x in (0 : ℝ)..1, gain F a b x) = 1) :
    gain F a b t ≤ 2 * Real.sqrt F := by
  have ht1 : 0 < 1 - t := by linarith
  let z := F - (a / t + b / (1-t))
  by_cases hz : z ≤ 0
  · simp [gain, show F - (a / t + b / (1-t)) ≤ 0 from hz, Real.sqrt_nonneg]
  have hz0 : 0 < z := lt_of_not_ge hz
  have hzF : z ≤ F := sub_le_self _ (add_nonneg (div_nonneg ha ht.le) (div_nonneg hb ht1.le))
  let e := z / (2*F)
  have he : 0 < e := by dsimp [e]; positivity
  have hhalf : e ≤ 1/2 := by
    dsimp [e]
    apply (div_le_iff₀ (by positivity : 0 < 2*F)).mpr
    linarith
  have he1 : 0 < 1-e := by linarith
  have heF : e * (2*F) = z := by dsimp [e]; field_simp
  let l := (1-e)*t
  let r := l+e
  have hl : 0 ≤ l := by dsimp [l]; positivity
  have hlr : l ≤ r := by dsimp [r]; linarith
  have hr : r ≤ 1 := by dsimp [r,l]; nlinarith [mul_nonneg he1.le ht1.le]
  have hsmall : IntervalIntegrable (gain F a b) volume l r := by
    apply integrable.mono_set
    rw [uIcc_of_le hlr, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc hl hr
  have hpt (x : ℝ) (hx : x ∈ Icc l r) : z/2 ≤ gain F a b x := by
    have hxl : (1-e)*t ≤ x := hx.1
    have hxr : (1-e)*(1-t) ≤ 1-x := by
      have := hx.2
      dsimp [r,l] at this
      linarith
    have h1 := div_le_div_of_nonneg_left ha (mul_pos he1 ht) hxl
    have h2 := div_le_div_of_nonneg_left hb (mul_pos he1 ht1) hxr
    have combined : a/x + b/(1-x) ≤ (a/t+b/(1-t))/(1-e) := by
      calc
        _ ≤ a/((1-e)*t)+b/((1-e)*(1-t)) := add_le_add h1 h2
        _ = _ := by field_simp
    have hupper : (a/t+b/(1-t))/(1-e) ≤ F-z/2 := by
      apply (div_le_iff₀ he1).mpr
      have hzEq : a/t+b/(1-t) = F-z := by dsimp [z]; ring
      nlinarith [mul_nonneg hz0.le he.le]
    exact le_trans (by linarith : z/2 ≤ F - (a/x+b/(1-x))) (le_max_left _ _)
  have lower := intervalIntegral.integral_mono_on hlr
    (intervalIntegrable_const (μ := volume)) hsmall hpt
  have upper := intervalIntegral.integral_mono_interval hl hlr hr
    (Filter.Eventually.of_forall fun x => (le_max_right _ _ : 0 ≤ gain F a b x)) integrable
  change (∫ x in l..r, gain F a b x) ≤ ∫ x in (0 : ℝ)..1, gain F a b x at upper
  rw [area] at upper
  rw [intervalIntegral.integral_const, smul_eq_mul] at lower
  have harea : e * (z/2) ≤ 1 := by dsimp [r] at lower; linarith
  have hs := Real.sq_sqrt hF.le
  have bound : z^2 ≤ 4*F := by
    nlinarith [mul_nonneg (sub_nonneg.mpr harea) hF.le,
      congrArg (fun x : ℝ => x*z) heF]
  change max z 0 ≤ _
  rw [max_eq_left hz0.le]
  nlinarith [Real.sqrt_nonneg F]

/-- Slack for the cut is exactly conserved by splitting its pending ranks. -/
theorem virtual_split (L x h : ℝ) (i j : ℕ) :
    (x + h * (i + 1)) + ((L-x) + h*(j+1)) =
      L + h * ((i : ℝ) + j + 2) := by ring

/-- Once the positive Bellman gain integrates to one, the normalized physical
window contributes at most one for any nonnegative padding on either side. -/
theorem drift {F a b W p L : ℝ} (hW : 0 < W) (hp : 0 ≤ p) (hL : 0 ≤ L)
    (fits : p+L ≤ W) (integ : IntervalIntegrable (gain F a b) volume 0 1)
    (area : (∫ x in (0 : ℝ)..1, gain F a b x) = 1) :
    (∫ x in (0 : ℝ)..L, gain F a b ((p+x)/W) / W) ≤ 1 := by
  have hl : 0 ≤ p/W := div_nonneg hp hW.le
  have hlr : p/W ≤ p/W+L/W := le_add_of_nonneg_right (div_nonneg hL hW.le)
  have hr : p/W+L/W ≤ 1 := by rw [←add_div, div_le_one hW]; exact fits
  have upper := intervalIntegral.integral_mono_interval hl hlr hr
    (Filter.Eventually.of_forall fun x => (le_max_right _ _ : 0 ≤ gain F a b x)) integ
  change (∫ x in p/W..p/W+L/W, gain F a b x) ≤ ∫ x in (0 : ℝ)..1, gain F a b x at upper
  rw [area] at upper
  simp_rw [add_div]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_add_div _ hW.ne']
  simpa [smul_eq_mul, hW.ne'] using upper

#print axioms peak
#print axioms virtual_split
#print axioms drift

end OnlineEmbedding
