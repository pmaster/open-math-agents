import OMAStatements.S_arxiv_2609_01866

namespace OMA.S_arxiv_2609_01866

abbrev K := (ZMod 2 × ZMod 2) × ZMod 3
abbrev VX := K ⊕ ((Fin 8 × ZMod 2) ⊕ ((Fin 8 × ZMod 2) ⊕ Fin 4))
abbrev VY := (Fin 5 × (ZMod 2 × ZMod 2)) ⊕
  ((Fin 4 × ZMod 3) ⊕ ((Fin 4 × ZMod 2) ⊕ (Fin 4 × ZMod 2)))

def moveX (g : K) : VX → VX
  | .inl k => .inl (g + k)
  | .inr (.inl (i,t)) => .inr (.inl (i,g.1.1 + t))
  | .inr (.inr (.inl (i,t))) => .inr (.inr (.inl (i,g.1.1 + g.1.2 + t)))
  | .inr (.inr (.inr i)) => .inr (.inr (.inr i))

def moveY (g : K) : VY → VY
  | .inl (i,t) => .inl (i,g.1 + t)
  | .inr (.inl (i,t)) => .inr (.inl (i,g.2 + t))
  | .inr (.inr (.inl (i,t))) => .inr (.inr (.inl (i,g.1.1 + t)))
  | .inr (.inr (.inr (i,t))) => .inr (.inr (.inr (i,g.1.1 + g.1.2 + t)))

def actionX : GraphAction K VX where
  graph := ⊥
  act := moveX
  zero_act := by
    rintro (v | ⟨i,t⟩ | ⟨i,t⟩ | i) <;> simp [moveX]
  add_act := by
    rintro g h (v | ⟨i,t⟩ | ⟨i,t⟩ | i) <;>
      simp [moveX, add_comm, add_left_comm]
  adj_act := by simp

def actionY : GraphAction K VY where
  graph := ⊥
  act := moveY
  zero_act := by
    rintro (⟨i,t⟩ | ⟨i,t⟩ | ⟨i,t⟩ | ⟨i,t⟩) <;> simp [moveY]
  add_act := by
    rintro g h (⟨i,t⟩ | ⟨i,t⟩ | ⟨i,t⟩ | ⟨i,t⟩) <;>
      simp [moveY, add_comm, add_left_comm]
  adj_act := by simp

private theorem count_empty {G V : Type} [AddGroup G] [Fintype G] [DecidableEq G]
    [Fintype V] [DecidableEq V] (A : GraphAction G V) (h : A.graph = ⊥)
    (g : G) (x y : ℕ) : quotientCount A g x y = x ^ cycles A Finset.univ g := by
  have hi : isolated A = Finset.univ := by ext v; simp [isolated, h]
  have hall (w : V) : w ∈ isolated A := hi.symm ▸ Finset.mem_univ w
  let D := {v // v ∉ isolated A}
  have : IsEmpty D := ⟨fun v => v.property (hall v.val)⟩
  let Q := {f : D → Fin x //
      (∀ v w, A.act g v.val = w.val → f v = f w) ∧
      (∀ v w, A.graph.Adj v.val w.val → f v = f w → y ≤ (f v).val)}
  let _ : Unique Q :=
    { default := ⟨isEmptyElim, by constructor <;> intro v <;> exact isEmptyElim v⟩
      uniq := fun _ => Subtype.ext (funext fun v => isEmptyElim v) }
  change x ^ cycles A (isolated A) g * Nat.card Q = _
  rw [Nat.card_unique, mul_one, hi]

private def degreeX (g : K) : ℕ :=
  if g.1 = 0 then (if g.2 = 0 then 48 else 40)
  else if g.1 = (1,0) then (if g.2 = 0 then 26 else 22)
  else if g.2 = 0 then 34 else 30

private def degreeY (g : K) : ℕ :=
  if g.1 = 0 then (if g.2 = 0 then 48 else 40)
  else if g.1 = (1,0) then (if g.2 = 0 then 30 else 22)
  else if g.2 = 0 then 34 else 26

private theorem cycles_X : ∀ g : K, cycles actionX Finset.univ g = degreeX g := by decide

private theorem cycles_Y : ∀ g : K, cycles actionY Finset.univ g = degreeY g := by decide

end OMA.S_arxiv_2609_01866

namespace OMA.S_arxiv_2609_01866

private lemma mem_subgroup_iff {A : Type} [AddGroup A] [Fintype A] [DecidableEq A]
    {H : Finset A} : H ∈ subgroups A ↔
      0 ∈ H ∧ (∀ a ∈ H, -a ∈ H) ∧ (∀ a ∈ H, ∀ b ∈ H, a+b ∈ H) := by
  simp [subgroups]

private def productsK : Finset (Finset K) :=
  ((subgroups (ZMod 2 × ZMod 2)).product (subgroups (ZMod 3))).image
    (fun pair => pair.1.product pair.2)

/-- The two projections of each subgroup element are its third and fourth multiples. -/
private lemma subgroups_K : subgroups K = productsK := by
  ext H
  constructor
  · intro hH
    obtain ⟨hzero,hneg,hadd⟩ := mem_subgroup_iff.mp hH
    let A : Finset (ZMod 2 × ZMod 2) := Finset.univ.filter fun a => (a,(0 : ZMod 3)) ∈ H
    let B : Finset (ZMod 3) := Finset.univ.filter fun b => ((0 : ZMod 2 × ZMod 2),b) ∈ H
    have ha (a) : a ∈ A ↔ (a,(0:ZMod 3)) ∈ H := by simp [A]
    have hb (b) : b ∈ B ↔ ((0:ZMod 2 × ZMod 2),b) ∈ H := by simp [B]
    have hA : A ∈ subgroups (ZMod 2 × ZMod 2) := by
      rw [mem_subgroup_iff]
      refine ⟨(ha 0).mpr hzero, fun a h => (ha _).mpr ?_, fun a h b h' => (ha _).mpr ?_⟩
      · simpa using hneg _ ((ha _).mp h)
      · simpa using hadd _ ((ha _).mp h) _ ((ha _).mp h')
    have hB : B ∈ subgroups (ZMod 3) := by
      rw [mem_subgroup_iff]
      refine ⟨(hb 0).mpr hzero, fun a h => (hb _).mpr ?_, fun a h b h' => (hb _).mpr ?_⟩
      · simpa using hneg _ ((hb _).mp h)
      · simpa using hadd _ ((hb _).mp h) _ ((hb _).mp h')
    refine Finset.mem_image.mpr ⟨(A,B),Finset.mem_product.mpr ⟨hA,hB⟩,?_⟩
    ext x
    change x ∈ A ×ˢ B ↔ x ∈ H
    rw [Finset.mem_product, ha, hb]
    constructor
    · rintro ⟨hv,ht⟩
      convert hadd _ hv _ ht using 1
      simp
    · intro hx
      have h2 := hadd _ hx _ hx
      have h3 := hadd _ h2 _ hx
      have h4 := hadd _ h2 _ h2
      have tr : ∀ g : K, (g+g)+g=(g.1,0) := by decide +kernel
      have qu : ∀ g : K, (g+g)+(g+g)=(0,g.2) := by decide +kernel
      exact ⟨tr _ ▸ h3, qu _ ▸ h4⟩
  · intro hx
    obtain ⟨⟨A,B⟩, hab,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hA,hB⟩ := Finset.mem_product.mp hab
    obtain ⟨a0,an,aa⟩ := mem_subgroup_iff.mp hA
    obtain ⟨b0,bn,ba⟩ := mem_subgroup_iff.mp hB
    rw [mem_subgroup_iff]
    exact ⟨Finset.mem_product.mpr ⟨a0,b0⟩,
        fun x h => Finset.mem_product.mpr ⟨an _ (Finset.mem_product.mp h).1,
          bn _ (Finset.mem_product.mp h).2⟩,
        fun x h y h' => Finset.mem_product.mpr ⟨aa _ (Finset.mem_product.mp h).1 _
          (Finset.mem_product.mp h').1, ba _ (Finset.mem_product.mp h).2 _
          (Finset.mem_product.mp h').2⟩⟩

lemma weight_K (g : K) : subgroupWeight g =
    if g.1 = 0 then (if g.2 = 0 then 11/3 else 11/12)
    else (if g.2 = 0 then 1 else 1/4) := by
  unfold subgroupWeight
  rw [subgroups_K]
  revert g
  decide +kernel

end OMA.S_arxiv_2609_01866



namespace OMA.S_arxiv_2609_01866

private lemma sum_K (f : K → ℚ) :
    ∑ g, f g =
      f ((0,0),0) + f ((0,0),1) + f ((0,0),2) +
      f ((1,0),0) + f ((1,0),1) + f ((1,0),2) +
      f ((0,1),0) + f ((0,1),1) + f ((0,1),2) +
      f ((1,1),0) + f ((1,1),1) + f ((1,1),2) := by
  have h : (Finset.univ : Finset K) = {
      ((0,0),0), ((0,0),1), ((0,0),2), ((1,0),0), ((1,0),1), ((1,0),2),
      ((0,1),0), ((0,1),1), ((0,1),2), ((1,1),0), ((1,1),1), ((1,1),2)} := by decide
  rw [h]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  ring

private theorem counterexample_multiorbital (x y : ℕ) :
    multiorbital actionX x y = multiorbital actionY x y := by
  simp only [multiorbital, count_empty actionX rfl, count_empty actionY rfl,
    cycles_X, cycles_Y, sum_K, weight_K]
  have h₂ : (2 : ZMod 3) ≠ 0 := by decide
  norm_num [degreeX, degreeY, Prod.ext_iff, h₂]
  ring

private theorem counterexample_orbital :
    orbital actionX 2 0 ≠ orbital actionY 2 0 := by
  simp only [orbital, count_empty actionX rfl, count_empty actionY rfl,
    cycles_X, cycles_Y, sum_K]
  have h₂ : (2 : ZMod 3) ≠ 0 := by decide
  norm_num [degreeX, degreeY, Prod.ext_iff, Fintype.card_prod, ZMod.card, h₂]

end OMA.S_arxiv_2609_01866

open OMA.S_arxiv_2609_01866 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2609_01866.main) := by
  intro h
  exact counterexample_orbital (h K VX VY actionX actionY
    (fun x y _ => counterexample_multiorbital x y) 2 0 (by decide))
