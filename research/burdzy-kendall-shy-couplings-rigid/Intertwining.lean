import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-!
# Operator intertwining and local volume rigidity

In the reflected Brownian motion argument, composition with a measurable
state map is an isometry on stationary L². The two-time distributions give
compression identities for the heat semigroup. Equality at times t and t+t
forces the isometry to intertwine the time-t operators. The final lemma proves
that a volume-preserving local contraction preserves interior distances.
-/

namespace ShyCoupling

open ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Compression of a self-adjoint operator and its square by the same isometry
forces the range of the isometry to be invariant, and identifies the restriction. -/
theorem intertwine_of_compression_sq
    (U : E →ₗᵢ[𝕜] F) (A : E →L[𝕜] E) (B : F →L[𝕜] F)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (h₁ : U.toContinuousLinearMap.adjoint ∘L (B ∘L U.toContinuousLinearMap) = A)
    (h₂ : U.toContinuousLinearMap.adjoint ∘L ((B ∘L B) ∘L U.toContinuousLinearMap) =
      A ∘L A) :
    B ∘L U.toContinuousLinearMap = U.toContinuousLinearMap ∘L A := by
  ext x
  change B (U x) = U (A x)
  have h₁x : U.toContinuousLinearMap.adjoint (B (U x)) = A x :=
    DFunLike.congr_fun h₁ x
  have h₂x : U.toContinuousLinearMap.adjoint (B (B (U x))) = A (A x) :=
    DFunLike.congr_fun h₂ x
  have cross : inner 𝕜 (B (U x)) (U (A x)) = inner 𝕜 (A x) (A x) := by
    change inner 𝕜 (B (U x)) (U.toContinuousLinearMap (A x)) = _
    rw [← adjoint_inner_left, h₁x]
  have squares : ‖B (U x)‖ ^ 2 = ‖A x‖ ^ 2 := by
    rw [apply_norm_sq_eq_inner_adjoint_left, apply_norm_sq_eq_inner_adjoint_left,
      isSelfAdjoint_iff'.mp hA, isSelfAdjoint_iff'.mp hB]
    change RCLike.re (inner 𝕜 (B (B (U x))) (U.toContinuousLinearMap x)) =
      RCLike.re (inner 𝕜 (A (A x)) x)
    rw [← adjoint_inner_left, h₂x]
  have hzero : ‖B (U x) - U (A x)‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := 𝕜), squares, U.norm_map, cross, inner_self_eq_norm_sq]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [hzero]))

/-- A self-adjoint semigroup compressed by an isometry intertwines with the
semigroup on the smaller space. Only the laws at t and t+t enter the proof. -/
theorem intertwine_of_semigroup_compression {T : Type*} [Add T]
    (U : E →ₗᵢ[𝕜] F) (P : T → E →L[𝕜] E) (Q : T → F →L[𝕜] F)
    (hP : ∀ t, IsSelfAdjoint (P t)) (hQ : ∀ t, IsSelfAdjoint (Q t))
    (hPadd : ∀ t s, P (t + s) = P t ∘L P s)
    (hQadd : ∀ t s, Q (t + s) = Q t ∘L Q s)
    (hcomp : ∀ t, U.toContinuousLinearMap.adjoint ∘L (Q t ∘L U.toContinuousLinearMap) =
      P t) (t : T) :
    Q t ∘L U.toContinuousLinearMap = U.toContinuousLinearMap ∘L P t := by
  apply intertwine_of_compression_sq U (P t) (Q t) (hP t) (hQ t) (hcomp t)
  simpa only [hPadd, hQadd] using hcomp (t + t)

end ShyCoupling

namespace ShyCoupling
open MeasureTheory Metric Set

/-- Volume preservation prevents a local contraction from decreasing the
distance between two points when their tangent half-distance balls lie in
the region of contraction. -/
theorem dist_eq_of_local_contraction
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
    {D S : Set V} {f : V → V} (hf : MeasurePreserving f (μ.restrict D) (μ.restrict D))
    (hSD : S ⊆ D) (hLip : LipschitzOnWith 1 f S) {x y : V}
    (hx : ball x (dist x y / 2) ⊆ S) (hy : ball y (dist x y / 2) ⊆ S) :
    dist (f x) (f y) = dist x y := by
  by_cases hxy : x = y
  · simp [hxy]
  let r := dist x y / 2
  have hr : 0 < r := half_pos (dist_pos.mpr hxy)
  have lip (a b : V) (ha : a ∈ S) (hb : b ∈ S) : dist (f a) (f b) ≤ dist a b := by
    simpa using hLip.dist_le_mul a ha b hb
  have map_ball (a : V) (ha : ball a r ⊆ S) :
      MapsTo f (ball a r) (ball (f a) r) :=
    fun z hz => (lip z a (ha hz) (ha (mem_ball_self hr))).trans_lt hz
  have hmaps : MapsTo f (ball x r ∪ ball y r) (ball (f x) r ∪ ball (f y) r) :=
    (map_ball x hx).union_union (map_ball y hy)
  have hdis : Disjoint (ball x r) (ball y r) := ball_disjoint_ball (by simp [r])
  have hle : μ (ball x r ∪ ball y r) ≤ μ (ball (f x) r ∪ ball (f y) r) := calc
    _ = μ.restrict D (ball x r ∪ ball y r) := by
      rw [Measure.restrict_apply (measurableSet_ball.union measurableSet_ball),
        inter_eq_left.mpr ((union_subset hx hy).trans hSD)]
    _ ≤ μ.restrict D (f ⁻¹' (ball (f x) r ∪ ball (f y) r)) :=
      measure_mono hmaps
    _ = μ.restrict D (ball (f x) r ∪ ball (f y) r) :=
      hf.measure_preimage (measurableSet_ball.union measurableSet_ball).nullMeasurableSet
    _ ≤ _ := Measure.le_iff'.mp Measure.restrict_le_self _
  have hge : Disjoint (ball (f x) r) (ball (f y) r) := by
    by_contra hh
    have hp := (isOpen_ball.inter isOpen_ball).measure_pos μ (not_disjoint_iff_nonempty_inter.mp hh)
    have hfin : μ (ball (f x) r ∪ ball (f y) r) < ⊤ :=
      (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨measure_ball_lt_top, measure_ball_lt_top⟩)
    have hl := ENNReal.lt_add_right hfin.ne hp.ne'
    rw [measure_union_add_inter _ measurableSet_ball] at hl
    rw [measure_union hdis measurableSet_ball] at hle
    simp only [Measure.addHaar_ball_center μ] at hl hle
    exact hl.not_ge hle
  have hdist := (disjoint_ball_ball_iff hr hr).mp hge
  refine le_antisymm (lip x y (hx (mem_ball_self hr)) (hy (mem_ball_self hr))) ?_
  simpa [r] using hdist

end ShyCoupling
