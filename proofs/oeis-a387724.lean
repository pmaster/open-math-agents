import OMAStatements.S_oeis_a387724

/-!
For each prime power dividing n, let S be its divisor sum divided by the
prime power, and T the shifted divisor sum divided by the same prime power.
The product of S^5/T^2 over all prime divisors equals
(σ(n)/n) * (σ(n)^2/(n * shiftedSigma(n)))^2. Only 2 and 3 can contribute
factors greater than 1. Their largest contributions are 243/128 and 256/243,
whose product is 2. Equality forces n = 6.
-/

open Finset

namespace OMA.S_oeis_a387724

private def geo (x : ℚ) (e : ℕ) := ∑ i ∈ range (e+1), x ^ i
private def hval (p q : ℚ) (e : ℕ) :=
  (geo p e / p ^ e) ^ 5 / (geo q e / p ^ e) ^ 2

private lemma geolower {x : ℚ} (hx : 0 ≤ x) (e : ℕ) :
    x ^ e ≤ geo x e := by
  exact single_le_sum (fun i _ => pow_nonneg hx i) (mem_range.mpr (by omega))

private lemma geoupper {x : ℚ} (hx : 1 < x) (e : ℕ) :
    geo x e / x ^ e ≤ x / (x-1) := by
  have hxp : 0 < x := by linarith
  rw [div_le_div_iff₀ (pow_pos hxp e) (by linarith : 0 < x-1)]
  have hsum := geom_sum_mul x (e+1)
  change (∑ i ∈ range (e+1), x^i) * (x - 1) ≤ x * x ^ e
  rw [hsum, pow_succ]
  linarith [mul_comm x (x^e)]

private lemma hpos {p q : ℚ} (hp : 0 < p) (hq : 0 < q) (e : ℕ) :
    0 < hval p q e := by
  have a := lt_of_lt_of_le (pow_pos hp e) (geolower hp.le e)
  have b := lt_of_lt_of_le (pow_pos hq e) (geolower hq.le e)
  unfold hval
  positivity

private lemma hupper {p q : ℚ} (hp : 1 < p) (hpq : p ≤ q) {k e : ℕ}
    (he : k ≤ e) :
    hval p q e ≤ (p/(p-1))^5 / ((q/p)^k)^2 := by
  have pp : 0 < p := by linarith
  have qp : 0 < q := by linarith
  have aa := geoupper hp e
  have bb : (q/p)^k ≤ geo q e / p^e := by
    calc
      (q/p)^k ≤ (q/p)^e := pow_le_pow_right₀ ((one_le_div pp).mpr hpq) he
      _ = q^e / p^e := div_pow _ _ _
      _ ≤ _ := div_le_div_of_nonneg_right (geolower qp.le e) (by positivity)
  have aa' : 0 ≤ geo p e / p ^ e := div_nonneg
    ((pow_nonneg pp.le _).trans (geolower pp.le _)) (by positivity)
  have bp : 0 < (q / p) ^ k := by positivity
  unfold hval
  exact div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)

private lemma large {p q : ℚ} (hp : 5 ≤ p) (hq : p + 2 ≤ q) {e : ℕ} (he : 0 < e) :
    hval p q e < 1 := by
  have pp : 0 < p := by linarith
  have qp : 0 < q := by linarith
  by_cases he1 : e = 1
  · subst e
    simp [hval, geo, sum_range_succ] 
    field_simp
    -- Expand at p = 5 + a and q = p + 2 + b. The difference has positive constant term and nonnegative coefficients.
    obtain ⟨a, ha, rfl⟩ := exists_nonneg_add_of_le hp
    obtain ⟨b, hb, rfl⟩ := exists_nonneg_add_of_le hq
    apply sub_pos.mp
    ring_nf
    positivity
  · have h := hupper (by linarith : 1 < p) (by linarith : p ≤ q) (show 2 ≤ e by omega)
    apply lt_of_le_of_lt h
    have hpm : 0 < p - 1 := by linarith
    field_simp
    obtain ⟨a, ha, rfl⟩ := exists_nonneg_add_of_le hp
    obtain ⟨b, hb, rfl⟩ := exists_nonneg_add_of_le hq
    apply sub_pos.mp
    ring_nf
    positivity

private lemma twoBound {e : ℕ} (he : e ≠ 1) : hval 2 3 e < 243/128 := by
  by_cases h : e < 4
  · interval_cases e <;> norm_num [hval, geo, sum_range_succ] at *
  · have h' := hupper (by norm_num : (1:ℚ) < 2) (by norm_num : (2:ℚ) ≤ 3)
         (show 4 ≤ e by omega)
    exact lt_of_le_of_lt h' (by norm_num)

private lemma threeBound {e : ℕ} (he : e ≠ 1) : hval 3 5 e < 256/243 := by
  by_cases h : e < 2
  · interval_cases e <;> norm_num [hval, geo, sum_range_succ] at *
  · have h' := hupper (by norm_num : (1:ℚ) < 3) (by norm_num : (3:ℚ) ≤ 5)
         (show 2 ≤ e by omega)
    exact lt_of_le_of_lt h' (by norm_num)

private lemma nextSpec (p : ℕ) : p+1 ≤ nextP p ∧ (nextP p).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes _)

private lemma next2 : nextP 2 = 3 := by
  have h := nextSpec 2
  exact le_antisymm (Nat.find_min' (Nat.exists_infinite_primes _) (by norm_num : 2+1 ≤ 3 ∧ Nat.Prime 3)) h.1

private lemma next3 : nextP 3 = 5 := by
  have h := nextSpec 3
  have h' : nextP 3 ≤ 5 := Nat.find_min' _ (by norm_num : 3+1 ≤ 5 ∧ Nat.Prime 5)
  have h4 : nextP 3 ≠ 4 := fun he => (by norm_num : ¬Nat.Prime 4) (he ▸ h.2)
  omega

private lemma nextGap {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    p+2 ≤ nextP p := by
  have ⟨hq, hprime⟩ := nextSpec p
  obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨b,hb⟩ := hprime.odd_of_ne_two (by omega)
  omega

private def weight (p : ℕ) : ℚ :=
  if p = 2 then 243/128 else if p = 3 then 256/243 else 1

private def expected (p : ℕ) : ℕ := if p = 2 ∨ p = 3 then 1 else 0

private lemma localPair {p e : ℕ} (hp : p.Prime) :
    hval p (nextP p) e ≤ weight p ∧
    (e ≠ expected p → hval p (nextP p) e < weight p) := by
  rcases eq_or_ne p 2 with rfl | hp2
  · rw [next2]
    by_cases h : e=1
    · subst e; norm_num [hval, geo, sum_range_succ, weight, expected]
    · exact ⟨(twoBound h).le, fun _ => twoBound h⟩
  rcases eq_or_ne p 3 with rfl | hp3
  · rw [next3]
    by_cases h : e=1
    · subst e; norm_num [hval, geo, sum_range_succ, weight, expected]
    · exact ⟨(threeBound h).le, fun _ => threeBound h⟩
  have h5 : 5 ≤ p := by
    have h := hp.two_le
    have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
    omega
  simp only [weight, expected, hp2, hp3, false_or, if_false]
  by_cases he : e = 0
  · subst e; norm_num [hval, geo]
  have h := large (by exact_mod_cast h5 : (5:ℚ) ≤ p)
    (by exact_mod_cast nextGap hp h5 : (p:ℚ)+2 ≤ nextP p) (show 0 < e by omega)
  exact ⟨h.le, fun _ => h⟩

private def indices (n : ℕ) := insert 2 (insert 3 ((n.primeFactors.erase 2).erase 3))

private lemma indices_mem {p n : ℕ} : p ∈ indices n ↔ p = 2 ∨ p = 3 ∨ p ∈ n.primeFactors := by
  simp [indices]; tauto

private lemma indices_prime {p n : ℕ} (h : p ∈ indices n) : p.Prime := by
  rcases indices_mem.mp h with rfl | rfl | h
  · norm_num
  · norm_num
  · exact Nat.prime_of_mem_primeFactors h

private lemma weights (n : ℕ) : ∏ p ∈ indices n, weight p = 2 := by
  have h1 : 2 ∉ insert 3 ((n.primeFactors.erase 2).erase 3) := by simp
  have h2 : 3 ∉ (n.primeFactors.erase 2).erase 3 := by simp
  have hx : ∏ p ∈ (n.primeFactors.erase 2).erase 3, weight p = 1 := by
    apply prod_eq_one
    intro p hp
    simp only [mem_erase] at hp
    simp [weight, hp.1, hp.2.1]
  rw [indices, prod_insert h1, prod_insert h2, hx]
  norm_num [weight]

private lemma extendProd {n : ℕ} (f : ℕ → ℕ → ℚ) (hz : ∀ p, f p 0 = 1) :
    ∏ p ∈ n.primeFactors, f p (n.factorization p) =
      ∏ p ∈ indices n, f p (n.factorization p) := by
  apply prod_subset (fun p hp => indices_mem.mpr (Or.inr (Or.inr hp)))
  intro p _ hp
  have he : n.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa using hp)
  rw [he, hz]

private lemma esNat (n : ℕ) (hn : n ≠ 0) :
    ∏ p ∈ indices n, (p : ℚ) ^ n.factorization p = n := by
  rw [← extendProd (n := n) (fun p e => (p:ℚ)^e) (fun _ => pow_zero _)]
  exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm

private lemma esSigma (n : ℕ) (hn : n ≠ 0) :
    ∏ p ∈ indices n, geo p (n.factorization p) = sigma n := by
  rw [← extendProd (n := n) (fun p e => geo p e) (by simp [geo])]
  simp only [geo]
  exact_mod_cast (by simpa using
    (ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (k := 1) hn).symm :
    ∏ p ∈ n.primeFactors, (∑ i ∈ range (n.factorization p + 1), p ^ i) = sigma n)

private lemma esShift (n : ℕ) :
    ∏ p ∈ indices n, geo (nextP p) (n.factorization p) = shiftedSigma n := by
  rw [← extendProd (n := n) (fun p e => geo (nextP p) e) (by simp [geo])]
  simp [shiftedSigma, geo]

private lemma esH (n : ℕ) (hn : n ≠ 0) :
    ∏ p ∈ indices n, hval p (nextP p) (n.factorization p) =
      ((sigma n : ℚ)/n)^5 / ((shiftedSigma n : ℚ)/n)^2 := by
  simp only [hval, prod_div_distrib, prod_pow, esNat n hn, esSigma n hn, esShift]

private lemma unique (n : ℕ) (hn : n ≠ 0) (hh : 2 ≤
    ∏ p ∈ indices n, hval p (nextP p) (n.factorization p)) : n = 6 := by
  have he (p : ℕ) (hp : p ∈ indices n) : n.factorization p = expected p := by
    by_contra hno
    have hl := Finset.prod_lt_prod (s := indices n)
      (f := fun p : ℕ => hval p (nextP p) (n.factorization p)) (g := weight)
      (fun i hi => hpos (by exact_mod_cast (indices_prime hi).pos)
        (by exact_mod_cast (nextSpec i).2.pos) _)
      (fun i hi => (localPair (e := n.factorization i) (indices_prime hi)).1)
      ⟨p,hp,(localPair (indices_prime hp)).2 hno⟩
    rw [weights] at hl
    linarith
  have ha := esNat n hn
  have : (∏ p ∈ indices n, (p : ℚ) ^ n.factorization p) =
      ∏ p ∈ indices n, (p : ℚ) ^ expected p :=
    prod_congr rfl (fun p hp => by rw [he p hp])
  rw [this] at ha
  have h1 : 2 ∉ insert 3 ((n.primeFactors.erase 2).erase 3) := by simp
  have h2 : 3 ∉ (n.primeFactors.erase 2).erase 3 := by simp
  have hx : ∏ p ∈ (n.primeFactors.erase 2).erase 3, (p:ℚ) ^ expected p = 1 := by
    apply prod_eq_one; intro p hp
    simp only [mem_erase] at hp
    simp [expected, hp.1, hp.2.1]
  rw [indices, prod_insert h1, prod_insert h2, hx] at ha
  norm_num [expected] at ha
  exact_mod_cast ha.symm

private lemma shiftPos (n : ℕ) : 0 < shiftedSigma n := by
  apply Finset.prod_pos
  intro p _
  have h := Finset.single_le_sum (s := range (n.factorization p + 1))
    (f := fun i => nextP p ^ i) (fun i _ => Nat.zero_le _)
    (mem_range.mpr (Nat.zero_lt_succ _) : 0 ∈ range (n.factorization p + 1))
  simpa using (lt_of_lt_of_le (by positivity : 0 < nextP p ^ 0) h)

private lemma nondef {n : ℕ} (hn : 0 < n) (hm : member n) (hd : 2*n ≤ sigma n) :
    n = 6 := by
  have nx : 0 < (n : ℚ) := by exact_mod_cast hn
  have sx : 0 < (sigma n : ℚ) := by exact_mod_cast ArithmeticFunction.sigma_pos 1 n hn.ne'
  have tx : 0 < (shiftedSigma n : ℚ) := by exact_mod_cast shiftPos n
  have hm' : (n:ℚ)*shiftedSigma n ≤ (sigma n : ℚ)^2 := by exact_mod_cast hm
  have hd' : 2*(n:ℚ) ≤ (sigma n:ℚ) := by exact_mod_cast hd
  have hab : 1 ≤ (sigma n:ℚ)^2 / ((n:ℚ)*shiftedSigma n) :=
    (one_le_div (mul_pos nx tx)).mpr hm'
  have hd'' : 2 ≤ (sigma n:ℚ)/n := (le_div_iff₀ nx).mpr hd'
  apply unique n hn.ne'
  rw [esH n hn.ne']
  calc
    (2:ℚ) = 2 * 1^2 := by norm_num
    _ ≤ ((sigma n:ℚ)/n) * ((sigma n:ℚ)^2 / ((n:ℚ)*shiftedSigma n))^2 := by gcongr
    _ = _ := by field_simp

private lemma sixValues : sigma 6 = 12 ∧ shiftedSigma 6 = 24 := by
  have htwo : Nat.Prime 2 := by norm_num
  have hthree : Nat.Prime 3 := by norm_num
  have hf : Nat.primeFactors 6 = {2,3} := by
    rw [show 6 = 2*3 by rfl, Nat.primeFactors_mul (by decide) (by decide), htwo.primeFactors, hthree.primeFactors]
    decide
  have h2 : Nat.factorization 6 2 = 1 := by
    rw [show 6 = 2*3 by rfl, Nat.factorization_mul (by decide) (by decide), htwo.factorization, hthree.factorization]
    norm_num [Finsupp.single_apply]
  have h3 : Nat.factorization 6 3 = 1 := by
    rw [show 6 = 2*3 by rfl, Nat.factorization_mul (by decide) (by decide), htwo.factorization, hthree.factorization]
    norm_num [Finsupp.single_apply]
  constructor
  · rw [sigma, ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (by decide)]
    norm_num [hf, h2, h3, prod_insert, sum_range_succ]
  · norm_num [shiftedSigma, hf, h2, h3, prod_insert, sum_range_succ, next2, next3]

theorem resolution : conjecture := by
  obtain ⟨h6, hs6⟩ := sixValues
  refine ⟨by norm_num [member, h6, hs6], ?_, ?_⟩
  · intro n hn hm
    exact ⟨nondef hn hm, fun h => by subst n; omega⟩
  · intro n hn hm hn6
    have h := lt_of_not_ge (fun h => hn6 (nondef hn hm h))
    have hs := ArithmeticFunction.sigma_pos 1 n hn.ne'
    have hmul := Nat.mul_lt_mul_of_pos_right h hs
    unfold member at hm
    by_contra! hno
    have hbad := Nat.mul_le_mul_left n hno
    nlinarith

end OMA.S_oeis_a387724

theorem OMA.solution : type_of% @OMA.S_oeis_a387724.main :=
  OMA.S_oeis_a387724.resolution
