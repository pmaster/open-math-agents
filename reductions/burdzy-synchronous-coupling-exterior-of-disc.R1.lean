import OMAStatements.S_burdzy_synchronous_coupling_exterior_of_disc
import Mathlib

/-!
Uniform estimates for hitting a small separation before a fixed time
imply the exterior-disc conclusion. The logarithmic rate comes from the
harmonic logarithm of the difference in Neumann coordinates.
Credit: @pmaster
-/

namespace OMA.R_burdzy_synchronous_coupling_exterior_of_disc_R1

open MeasureTheory ProbabilityTheory Set Filter
open OMA.S_burdzy_synchronous_coupling_exterior_of_disc
open scoped ENNReal NNReal Topology

/-- The stochastic step. Estimate, uniformly in the finite horizon N, the
probability of reaching separation less than 1/(k+1) while the distance
stays below a fixed radius throughout that horizon. -/
def H1 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U V : ℝ≥0 → Ω → ℝ) (X Y : ℝ≥0 → Ω → ℂ)
    (c : ℂ) (r : ℝ) (x y : ℂ),
    0 < r → r ≤ ‖x - c‖ → r ≤ ‖y - c‖ → x ≠ y →
    IsBrownianReal U P → IsBrownianReal V P →
    IndepFun (fun ω t => U t ω) (fun ω t => V t ω) P →
    (∀ t, AEMeasurable (X t) P ∧ AEMeasurable (Y t) P) →
    (∀ᵐ ω ∂P,
      let driver := fun t => Complex.mk (U t ω) (V t ω)
      Reflects c r x driver (fun t => X t ω) ∧
      Reflects c r y driver (fun t => Y t ω)) →
    ∀ R : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k N : ℕ,
      P {ω | (∀ t ≤ (N : ℝ≥0), dist (X t ω) (Y t ω) ≤ R) ∧
        ∃ t ≤ (N : ℝ≥0), dist (X t ω) (Y t ω) < 1 / ((k : ℝ) + 1)} ≤
        ENNReal.ofReal (C / Real.log ((k : ℝ) + 2))

/-- The measure-theoretic step for arbitrary processes with continuous paths
almost surely. No Markov, Brownian or independence hypothesis is needed. -/
def H2 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (d : Ω → ℝ≥0 → ℝ),
    (∀ᵐ ω ∂P, Continuous (d ω)) →
    (∀ R : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k N : ℕ,
      P {ω | (∀ t ≤ (N : ℝ≥0), d ω t ≤ R) ∧
        ∃ t ≤ (N : ℝ≥0), d ω t < 1 / ((k : ℝ) + 1)} ≤
        ENNReal.ofReal (C / Real.log ((k : ℝ) + 2))) →
    ∀ᵐ ω ∂P, ∃ ε : ℝ, 0 < ε ∧ ∀ T : ℝ≥0, ∃ t ≥ T, ε ≤ d ω t

theorem main : H1 → H2 → type_of% @OMA.S_burdzy_synchronous_coupling_exterior_of_disc.main := by
  intro h1 h2 Ω mΩ P hP U V X Y c r x y hr hx hy hxy hU hV hind hmeas hrefl
  have bounds := h1 Ω P U V X Y c r x y hr hx hy hxy hU hV hind hmeas hrefl
  have hcont : ∀ᵐ ω ∂P, Continuous (fun t => dist (X t ω) (Y t ω)) := by
    filter_upwards [hrefl] with ω hω
    exact hω.1.1.dist hω.2.1
  have good := h2 Ω P (fun ω t => dist (X t ω) (Y t ω)) hcont bounds
  have heq := measure_congr (ae_eq_univ.mpr (ae_iff.mp good))
  exact lt_of_lt_of_eq (by simp : 0 < P (univ : Set Ω)) heq.symm

end OMA.R_burdzy_synchronous_coupling_exterior_of_disc_R1
