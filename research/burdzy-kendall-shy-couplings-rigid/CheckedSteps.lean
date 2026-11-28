import OMAStatements.S_burdzy_kendall_shy_couplings_rigid
import Mathlib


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


namespace ShyCoupling

open Metric Set
open scoped InnerProductSpace Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- An exact distance-preserving map on an open ball is the restriction of an
ambient rigid motion. The scaled basis points used in the proof lie strictly
inside the given ball. -/
theorem exists_affineIsometryEquiv_eqOn_ball {f : V → V} {c : V} {r : ℝ}
    (hr : 0 < r) (hd : ∀ x ∈ ball c r, ∀ y ∈ ball c r, dist (f x) (f y) = dist x y) :
    ∃ R : V ≃ᵃⁱ[ℝ] V, EqOn f R (ball c r) := by
  classical
  have hc := mem_ball_self (x := c) hr
  have hinner (x y : V) (hx : x ∈ ball c r) (hy : y ∈ ball c r) :
      ⟪f x - f c, f y - f c⟫_ℝ = ⟪x - c, y - c⟫_ℝ := by
    simp only [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      sub_sub_sub_cancel_right, ← dist_eq_norm, hd x hx c hc, hd y hy c hc, hd x hx y hy]
  let b := stdOrthonormalBasis ℝ V
  let q := r / 2
  have hq : 0 < q := half_pos hr
  let p (i : Fin (Module.finrank ℝ V)) := q • b i + c
  have hp (i) : p i ∈ ball c r := by
    simp only [p, mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos hq, b.orthonormal.1 i, mul_one]
    exact half_lt_self hr
  let w (i : Fin (Module.finrank ℝ V)) := q⁻¹ • (f (p i) - f c)
  have hw : Orthonormal ℝ w := by
    apply orthonormal_iff_ite.mpr
    intro i j
    calc
      ⟪w i, w j⟫_ℝ = q⁻¹ * (q⁻¹ * ⟪p i - c, p j - c⟫_ℝ) := by
        simp only [w, real_inner_smul_left, real_inner_smul_right,
          hinner (p i) (p j) (hp i) (hp j)]
      _ = ⟪b i, b j⟫_ℝ := by
        simp only [p, add_sub_cancel_right, real_inner_smul_left, real_inner_smul_right]
        field_simp
      _ = _ := orthonormal_iff_ite.mp b.orthonormal i j
  let b' := OrthonormalBasis.mk hw
    (hw.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have hb' (i) : b' i = w i := by simp [b']
  let L := b.equiv b' (Equiv.refl _)
  have hL (i) : L (b i) = b' i := by simp [L]
  have hcoord (x) (hx : x ∈ ball c r) : f x - f c = L (x - c) := by
    apply b'.repr.injective
    ext i
    rw [b'.repr_apply_apply, b'.repr_apply_apply, ← hL i, L.inner_map_map, hL i,
      hb' i, real_inner_smul_left, hinner (p i) x (hp i) hx]
    simp [p, real_inner_smul_left, hq.ne']
  let R := ((AffineIsometryEquiv.constVAdd ℝ V (-c)).trans L.toAffineIsometryEquiv).trans
    (AffineIsometryEquiv.constVAdd ℝ V (f c))
  refine ⟨R, fun x hx => ?_⟩
  change f x = f c + L (-c + x)
  rw [add_comm (-c) x, ← sub_eq_add_neg, ← hcoord x hx]
  abel

/-- On a connected open domain, locally preserving the ambient distance for
all pairs on relative neighborhoods forces a single ambient rigid motion. -/
theorem exists_affineIsometryEquiv_eqOn_of_locally_dist {D : Set V} (hD : IsOpen D)
    (hc : IsConnected D) {f : V → V}
    (hd : ∀ x ∈ D, ∃ r > 0, ∀ y ∈ D ∩ ball x r, ∀ z ∈ D ∩ ball x r,
      dist (f y) (f z) = dist y z) :
    ∃ R : V ≃ᵃⁱ[ℝ] V, EqOn f R D := by
  classical
  have charts (x : D) : ∃ (r : ℝ) (R : V ≃ᵃⁱ[ℝ] V), 0 < r ∧ EqOn f R (ball x.val r) := by
    obtain ⟨r, hr, hdist⟩ := hd x.val x.property
    obtain ⟨s, hs, hsub⟩ := isOpen_iff.mp hD x.val x.property
    have hp : 0 < min r s := lt_min hr hs
    have hinc : ball x.val (min r s) ⊆ D ∩ ball x.val r := fun _ h =>
      ⟨hsub (ball_subset_ball (min_le_right ..) h), ball_subset_ball (min_le_left ..) h⟩
    obtain ⟨R, hR⟩ := exists_affineIsometryEquiv_eqOn_ball hp
      (fun y hy z hz => hdist y (hinc hy) z (hinc hz))
    exact ⟨_, R, hp, hR⟩
  choose r R hr hR using charts
  have hconst : IsLocallyConstant R := by
    apply (IsLocallyConstant.iff_exists_open R).mpr
    intro x
    refine ⟨Subtype.val ⁻¹' ball x.val (r x), isOpen_ball.preimage continuous_subtype_val,
      mem_ball_self (hr x), ?_⟩
    intro y hy
    let S := ball x.val (r x) ∩ ball y.val (r y)
    have hsp : affineSpan ℝ S = ⊤ := (isOpen_ball.inter isOpen_ball).affineSpan_eq_top
      ⟨y.val, hy, mem_ball_self (hr y)⟩
    have hag : EqOn (R y).toAffineEquiv (R x).toAffineEquiv S :=
      fun _ hz => ((hR y) hz.2).symm.trans ((hR x) hz.1)
    have heq := AffineEquiv.ext_on hsp (R y).toAffineEquiv (R x).toAffineEquiv hag
    ext z
    exact DFunLike.congr_fun heq z
  let : ConnectedSpace D := isConnected_iff_connectedSpace.mp hc
  obtain ⟨a, ha⟩ := hc.nonempty
  refine ⟨R ⟨a, ha⟩, fun x hx => ?_⟩
  let y : D := ⟨x, hx⟩
  exact ((hR y) (mem_ball_self (hr y))).trans
    (DFunLike.congr_fun (hconst.apply_eq_of_preconnectedSpace y ⟨a, ha⟩) x)

end ShyCoupling


namespace ShyCoupling.Fold

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)

def foldX (x : ℝ) : ℝ := min x (20 - x)

def project (p : Space) : Plane :=
  WithLp.toLp 2 ![foldX (p 0), p 1]

def rotate (u : Plane) : Plane := WithLp.toLp 2 (fun i => 10 - u i)

/-- The closed annulus of the manuscript, including both boundaries. -/
def frame : Set Plane := {u |
    (∀ i, 0 ≤ u i ∧ u i ≤ 10) ∧
    (u 0 ≤ 4 ∨ 6 ≤ u 0 ∨ u 1 ≤ 4 ∨ 6 ≤ u 1)}

/-- Coordinate description of the open stepped prism, including the interior
part of the seam where x = 10 and z < 1. -/
def domain : Set Space := {p |
    0 < p 0 ∧ p 0 < 20 ∧ 0 < p 1 ∧ p 1 < 10 ∧ 0 < p 2 ∧ p 2 < 2 ∧
    (p 0 < 10 ∨ p 2 < 1) ∧
    (foldX (p 0) < 4 ∨ 6 < foldX (p 0) ∨ p 1 < 4 ∨ 6 < p 1)}

theorem fold_square_le (x y : ℝ) : (foldX x - foldX y)^2 ≤ (x-y)^2 := by
  by_cases hx : x ≤ 10 <;> by_cases hy : y ≤ 10
  · rw [foldX, foldX, min_eq_left (by linarith : x ≤ 20-x),
        min_eq_left (by linarith : y ≤ 20-y)]
  · rw [foldX, foldX, min_eq_left (by linarith : x ≤ 20-x),
        min_eq_right (by linarith : 20-y ≤ y)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (by linarith : 0 ≤ y-10)]
  · rw [foldX, foldX, min_eq_right (by linarith : 20-x ≤ x),
        min_eq_left (by linarith : y ≤ 20-y)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (by linarith : 0 ≤ x-10)]
  · rw [foldX, foldX, min_eq_right (by linarith : 20-x ≤ x),
        min_eq_right (by linarith : 20-y ≤ y)]
    nlinarith

theorem project_contraction (p q : Space) : dist (project p) (project q) ≤ dist p q := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    project, Real.dist_eq, sq_abs]
  change (foldX (p 0) - foldX (q 0))^2 + (p 1-q 1)^2 ≤
    (p 0-q 0)^2 + ((p 1-q 1)^2 + (p 2-q 2)^2)
  linarith [fold_square_le (p 0) (q 0), sq_nonneg (p 2-q 2)]

theorem rotate_twice (u : Plane) : rotate (rotate u) = u := by
  ext i
  simp [rotate]

theorem project_lipschitz : LipschitzWith 1 project :=
  LipschitzWith.of_dist_le_mul fun p q => by simpa using project_contraction p q

def projectMap : C(Space, Plane) := ⟨project, project_lipschitz.continuous⟩

theorem rotate_dist (u v : Plane) : dist (rotate u) (rotate v) = dist u v := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change dist (10-u i) (10-v i) ^ 2 = dist (u i) (v i) ^ 2
  simp only [Real.dist_eq]
  rw [show 10 - u i - (10 - v i) = -(u i - v i) by ring, abs_neg]

def rotateMap : C(Plane, Plane) :=
  ⟨rotate, (Isometry.of_dist_eq rotate_dist).continuous⟩

theorem frame_closed : IsClosed frame := by
  have h0 : Continuous (fun u : Plane => u 0) := by fun_prop
  have h1 : Continuous (fun u : Plane => u 1) := by fun_prop
  have hall : IsClosed {u : Plane | ∀ i, 0 ≤ u i ∧ u i ≤ 10} := by
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    have hi : Continuous (fun u : Plane => u i) := by fun_prop
    exact (isClosed_le continuous_const hi).inter (isClosed_le hi continuous_const)
  exact hall.inter ((isClosed_le h0 continuous_const).union ((isClosed_le continuous_const h0).union
    ((isClosed_le h1 continuous_const).union (isClosed_le continuous_const h1))))

theorem project_domain {p : Space} (hp : p ∈ domain) : project p ∈ frame := by
  obtain ⟨hx0,hx20,hy0,hy10,_,_,_,hh⟩ := hp
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · change 0 ≤ min (p 0) (20-p 0) ∧ min (p 0) (20-p 0) ≤ 10
      refine ⟨le_min hx0.le (by linarith), ?_⟩
      by_cases hx : p 0 ≤ 10
      · exact (min_le_left _ _).trans hx
      · exact (min_le_right _ _).trans (by linarith : 20 - p 0 ≤ 10)
    · exact ⟨hy0.le,hy10.le⟩
  · change foldX (p 0) ≤ 4 ∨ 6 ≤ foldX (p 0) ∨ p 1 ≤ 4 ∨ 6 ≤ p 1
    exact hh.imp (fun h => h.le) (fun h => h.imp (fun k => k.le)
      (fun k => k.imp (fun l => l.le) (fun l => l.le)))

theorem project_closure {p : Space} (hp : p ∈ closure domain) : project p ∈ frame := by
  have h : domain ⊆ project ⁻¹' frame := fun _ => project_domain
  exact closure_minimal h (frame_closed.preimage project_lipschitz.continuous) hp

theorem rotate_separated {u : Plane} (hu : u ∈ frame) : 2 ≤ dist u (rotate u) := by
  apply (sq_le_sq₀ (by norm_num) dist_nonneg).mp
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  change (2:ℝ)^2 ≤ (u 0-(10-u 0))^2 + (u 1-(10-u 1))^2
  rcases hu.2 with a | a | a | a
  · nlinarith [sq_nonneg (u 1 - (10-u 1)), sq_nonneg (u 0-4)]
  · nlinarith [sq_nonneg (u 1 - (10-u 1)), sq_nonneg (u 0-6)]
  · nlinarith [sq_nonneg (u 0 - (10-u 0)), sq_nonneg (u 1-4)]
  · nlinarith [sq_nonneg (u 0 - (10-u 0)), sq_nonneg (u 1-6)]

theorem separation_of_lifts {p q : Space} (h : project q = rotate (project p))
    (hu : project p ∈ frame) : 2 ≤ dist p q := by
  calc
    2 ≤ dist (project p) (rotate (project p)) := rotate_separated hu
    _ = dist (project p) (project q) := by rw [h]
    _ ≤ dist p q := project_contraction p q

end ShyCoupling.Fold


/-!
# Lifting a symmetry of projected paths

Disintegrating a probability law along a measurable projection constructs a
coupling over any law-preserving transformation of the projected space.
For a pointwise 1-Lipschitz projection of continuous paths, a uniform
separation on the projected paths transfers to both lifted paths.
-/

namespace ShyCoupling

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

/-- Lift a transformation of the projected law to a coupling of the original
law with itself. The base transformation need only preserve the law. -/
theorem exists_coupling_over_map
    {X Z : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Z] [MeasurableEq Z]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (s : Z → Z) (hs : MeasurePreserving s (μ.map π) (μ.map π)) :
    ∃ γ : Measure (X × X), IsProbabilityMeasure γ ∧ γ.map Prod.fst = μ ∧
      γ.map Prod.snd = μ ∧ ∀ᵐ xy ∂γ, π xy.2 = s (π xy.1) := by
  let K : Kernel Z X := condDistrib id π μ
  let u := s ∘ π
  have hu : Measurable u := hs.measurable.comp hπ
  have hmap : μ.map u = μ.map π := by
    rw [← Measure.map_map hs.measurable hπ, hs.map_eq]
  let κ := K.comap u hu
  refine ⟨μ ⊗ₘ κ, inferInstance, Measure.fst_compProd _ _, ?_, ?_⟩
  · change (μ ⊗ₘ κ).snd = μ
    rw [Measure.snd_compProd]
    change (K.comap u hu) ∘ₘ μ = μ
    rw [← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
      Measure.deterministic_comp_eq_map, hmap]
    simpa [K] using (condDistrib_comp_map (μ := μ) hπ.aemeasurable
      (measurable_id.aemeasurable : AEMeasurable (id : X → X) μ))
  · have hgraph : ∀ᵐ zx ∂((μ.map π) ⊗ₘ K), π zx.2 = zx.1 := by
      rw [show (μ.map π) ⊗ₘ K = μ.map (fun x => (π x, x)) from
        compProd_map_condDistrib measurable_id.aemeasurable]
      apply (ae_map_iff (hπ.prodMk measurable_id).aemeasurable
        (measurableSet_eq_fun (hπ.comp measurable_snd) measurable_fst)).mpr
      exact Filter.Eventually.of_forall fun _ => rfl
    have hfib := Measure.ae_ae_of_ae_compProd hgraph
    have hfib' : ∀ᵐ z ∂μ.map u, ∀ᵐ x ∂K z, π x = z := hmap.symm ▸ hfib
    apply Measure.ae_compProd_of_ae_ae
    · exact measurableSet_eq_fun (hπ.comp measurable_snd) (hu.comp measurable_fst)
    · simpa only [κ, Kernel.comap_apply, u, Function.comp_apply] using
        ae_of_ae_map hu.aemeasurable hfib'

section Paths

variable {T E F : Type*} [TopologicalSpace T] [PseudoMetricSpace E] [PseudoMetricSpace F]
  [MeasurableSpace C(T, E)] [BorelSpace C(T, E)] [StandardBorelSpace C(T, E)]
  [Nonempty C(T, E)] [MeasurableSpace C(T, F)] [BorelSpace C(T, F)] [MeasurableEq C(T, F)]

/-- A separation that holds at every time on almost every projected path
holds at every time almost surely under an explicitly constructed lift.
The exceptional set here is a single path event for all times. -/
theorem exists_separated_path_coupling
    (μ : Measure C(T, E)) [IsProbabilityMeasure μ] (π : C(E, F))
    (hπ : LipschitzWith 1 π) (s : C(T, F) → C(T, F))
    (hs : MeasurePreserving s (μ.map π.comp) (μ.map π.comp))
    (ε : ℝ) (hgap : ∀ᵐ z ∂μ.map π.comp, ∀ t : T, ε ≤ dist (z t) (s z t)) :
    ∃ γ : Measure (C(T, E) × C(T, E)), IsProbabilityMeasure γ ∧
      γ.map Prod.fst = μ ∧ γ.map Prod.snd = μ ∧
      γ {xy | ¬ ∀ t : T, ε ≤ dist (xy.1 t) (xy.2 t)} = 0 := by
  have hm : Measurable (π.comp : C(T,E) → C(T,F)) := π.continuous_postcomp.measurable
  obtain ⟨γ, hprob, hfst, hsnd, hxy⟩ := exists_coupling_over_map μ π.comp hm s hs
  refine ⟨γ,hprob,hfst,hsnd,?_⟩
  apply ae_iff.mp
  have hbase : ∀ᵐ w ∂μ, ∀ t : T, ε ≤ dist (π (w t)) (s (π.comp w) t) :=
    ae_of_ae_map hm.aemeasurable hgap
  have hfstgap : ∀ᵐ xy ∂γ, ∀ t : T, ε ≤ dist (π (xy.1 t)) (s (π.comp xy.1) t) :=
    ae_of_ae_map measurable_fst.aemeasurable (hfst.symm ▸ hbase)
  filter_upwards [hxy,hfstgap] with xy hxy hxygap
  intro t
  have ht : π (xy.2 t) = s (π.comp xy.1) t := congrArg (fun z : C(T,F) => z t) hxy
  exact (ht ▸ hxygap t).trans (by simpa using hπ.dist_le_mul (xy.1 t) (xy.2 t))

end Paths

end ShyCoupling

namespace OMA.S_burdzy_kendall_shy_couplings_rigid
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
local instance (d : ℕ) : BorelSpace (Paths d) := ⟨rfl⟩
theorem exists_shy_of_projected_symmetry {d k : ℕ} {D : Set (E d)}
    (μ : Measure (Paths d)) (hμ : ReflectedLaw D μ)
    (π : C(E d, E k)) (hπ : LipschitzWith 1 π)
    (s : Paths k → Paths k) (hs : MeasurePreserving s (μ.map π.comp) (μ.map π.comp))
    (ε : ℝ) (hε : 0 < ε)
    (hgap : ∀ᵐ z ∂μ.map π.comp, ∀ t : ℝ≥0, ε ≤ dist (z t) (s z t)) :
    ∃ γ : Measure (Paths d × Paths d), Shy D γ := by
  have : IsProbabilityMeasure μ := hμ.1
  obtain ⟨γ, hγ, hfst, hsnd, hzero⟩ :=
    ShyCoupling.exists_separated_path_coupling μ π hπ s hs ε hgap
  let _ : IsProbabilityMeasure γ := hγ
  refine ⟨γ, hγ, hfst.symm ▸ hμ, hsnd.symm ▸ hμ, ε, hε, ?_⟩
  have heq := measure_of_measure_compl_eq_zero
    (s := {p : Paths d × Paths d | ∀ t : ℝ≥0, ε ≤ dist (p.1 t) (p.2 t)}) hzero
  simpa [heq] using (zero_lt_one : (0 : ℝ≥0∞) < 1)
end OMA.S_burdzy_kendall_shy_couplings_rigid


namespace OMA.S_burdzy_kendall_shy_couplings_rigid

open MeasureTheory Set
open scoped NNReal ENNReal
open ShyCoupling.Fold

local instance (d : ℕ) : BorelSpace (Paths d) := ⟨rfl⟩

/-- On the stepped domain, an actual reflected marginal whose folded law
is invariant under the half-turn admits a shy coupling. -/
theorem shy_on_step_of_invariant_projection (μ : Measure (Paths 3))
    (hμ : ReflectedLaw domain μ)
    (hs : MeasurePreserving (rotateMap.comp : Paths 2 → Paths 2)
      (μ.map projectMap.comp) (μ.map projectMap.comp)) :
    ∃ γ : Measure (Paths 3 × Paths 3), Shy domain γ := by
  apply exists_shy_of_projected_symmetry μ hμ projectMap project_lipschitz
    rotateMap.comp hs 2 (by norm_num)
  have closed : IsClosed {z : Paths 2 | ∀ t : ℝ≥0, z t ∈ frame} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun t => frame_closed.preimage (continuous_eval_const t)
  have hmem : ∀ᵐ z ∂μ.map projectMap.comp, ∀ t : ℝ≥0, z t ∈ frame := by
    apply (ae_map_iff (ContinuousMap.continuous_postcomp projectMap).measurable.aemeasurable
      closed.measurableSet).2
    filter_upwards [hμ.2.1] with p hp
    exact fun t => project_closure (hp t)
  filter_upwards [hmem] with z hz
  exact fun t => rotate_separated (hz t)

end OMA.S_burdzy_kendall_shy_couplings_rigid


#print axioms ShyCoupling.intertwine_of_semigroup_compression
#print axioms ShyCoupling.dist_eq_of_local_contraction
#print axioms ShyCoupling.exists_affineIsometryEquiv_eqOn_of_locally_dist
#print axioms ShyCoupling.exists_coupling_over_map
#print axioms OMA.S_burdzy_kendall_shy_couplings_rigid.shy_on_step_of_invariant_projection
