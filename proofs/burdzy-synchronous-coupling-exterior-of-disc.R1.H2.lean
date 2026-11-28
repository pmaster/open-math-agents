import OMAReductions.R_burdzy_synchronous_coupling_exterior_of_disc_R1
import Mathlib

/-! A uniform finite-horizon annular estimate yields late separation almost surely.
Credit: @pmaster -/

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace ExteriorAnnularBounds

/-- A uniform finite-horizon hitting estimate also bounds the event of hitting
the target at any time while staying below the outer radius forever. -/
theorem global_bound_of_finite_horizon {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (d : Ω → ℝ≥0 → ℝ) (R ε : ℝ) (b : ℝ≥0∞)
    (h : ∀ N : ℕ, P {ω | (∀ t ≤ (N : ℝ≥0), d ω t ≤ R) ∧
      ∃ t ≤ (N : ℝ≥0), d ω t < ε} ≤ b) :
    P {ω | (∀ t, d ω t ≤ R) ∧ ∃ t, d ω t < ε} ≤ b := by
  let s (N : ℕ) := {ω | (∀ t, d ω t ≤ R) ∧ ∃ t ≤ (N : ℝ≥0), d ω t < ε}
  have hm : Monotone s := by
    intro M N hMN ω hω
    obtain ⟨t, ht, hd⟩ := hω.2
    exact ⟨hω.1, t, ht.trans (by exact_mod_cast hMN), hd⟩
  have hu : {ω | (∀ t, d ω t ≤ R) ∧ ∃ t, d ω t < ε} ⊆ ⋃ N, s N := by
    rintro ω ⟨hr, t, hsmall⟩
    obtain ⟨N, hN⟩ := exists_nat_ge t
    exact mem_iUnion.mpr ⟨N, hr, t, hN, hsmall⟩
  apply (measure_mono hu).trans
  rw [hm.measure_iUnion]
  refine iSup_le fun N => (measure_mono ?_).trans (h N)
  intro ω hω
  exact ⟨fun t _ => hω.1 t, hω.2⟩

theorem logarithmic_bound_tends_to_zero (C : ℝ) :
    Tendsto (fun k : ℕ => ENNReal.ofReal (C / Real.log ((k : ℝ) + 2))) atTop (𝓝 0) := by
  have hk : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds (x := C)).div_atTop (Real.tendsto_log_atTop.comp hk)
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp h

theorem separation_of_annular_bounds {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (d : Ω → ℝ≥0 → ℝ)
    (hc : ∀ᵐ ω ∂P, Continuous (d ω))
    (bounds : ∀ R : ℕ, ∃ b : ℕ → ℝ≥0∞, Tendsto b atTop (𝓝 0) ∧ ∀ k : ℕ,
      P {ω | (∀ t, d ω t ≤ R) ∧ ∃ t, d ω t < 1 / ((k : ℝ) + 1)} ≤ b k) :
    ∀ᵐ ω ∂P, ∃ ε : ℝ, 0 < ε ∧ ∀ T : ℝ≥0, ∃ t ≥ T, ε ≤ d ω t := by
  let bad (R : ℕ) := {ω | (∀ t, d ω t ≤ R) ∧
      ∀ k : ℕ, ∃ t, d ω t < 1 / ((k : ℝ) + 1)}
  have hnull (R : ℕ) : P (bad R) = 0 := by
    obtain ⟨b, hlim, hb⟩ := bounds R
    apply le_antisymm _ bot_le
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
    intro k
    refine (measure_mono ?_).trans (hb k)
    intro ω hω
    exact ⟨hω.1, hω.2 k⟩
  have hgood : ∀ᵐ ω ∂P, ∀ R : ℕ, ω ∉ bad R :=
    ae_all_iff.mpr (fun R => ae_iff.mpr (by simpa using hnull R))
  filter_upwards [hc, hgood] with ω hcont hω
  by_contra! h
  obtain ⟨T, hT⟩ := h 1 zero_lt_one
  obtain ⟨s, _, hs⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (0 : ℝ≥0) ≤ T from bot_le)) hcont.continuousOn
  obtain ⟨R, hR⟩ := exists_nat_ge (max 1 (d ω s))
  apply hω R
  constructor
  · intro t
    rcases le_total t T with ht | ht
    · exact (hs ⟨bot_le, ht⟩).trans ((le_max_right _ _).trans hR)
    · exact (hT t ht).le.trans ((le_max_left _ _).trans hR)
  · intro k
    obtain ⟨t, ht⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨t, ht t le_rfl⟩

end ExteriorAnnularBounds

open ExteriorAnnularBounds

theorem OMA.solution : OMA.R_burdzy_synchronous_coupling_exterior_of_disc_R1.H2 := by
  intro Ω _ P d hc bounds
  apply separation_of_annular_bounds P d hc
  intro R
  obtain ⟨C, _, hC⟩ := bounds R
  refine ⟨_, logarithmic_bound_tends_to_zero C, fun k => ?_⟩
  exact global_bound_of_finite_horizon P d R _ _ (hC k)
