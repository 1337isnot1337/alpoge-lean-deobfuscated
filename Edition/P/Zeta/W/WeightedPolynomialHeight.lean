/- Reading edition
Develops a weighted height summing absolute coefficients times powers of W, proving
subadditivity, product growth by 3H per linear factor, monotonicity under division, and a
4H power bound on chart entries.
-/

module
public import P.Zeta.N.NodePolynomialJetCoordinateMaps
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.NodeDegreeBounds.WeightedHeight

open ZetaTheory.Probabilistic.NodeDegreeBounds Polynomial

def weightedHeight (W : ℤ) (f : ℤ[X]) : ℤ := ∑ s ∈ Finset.range (f.natDegree + 1), |f.coeff s| * W ^ s

theorem weightedHeight_eq_sum_range (W : ℤ) {f : ℤ[X]} {N : ℕ} (hN : f.natDegree < N) :
    weightedHeight W f = ∑ s ∈ Finset.range N, |f.coeff s| * W ^ s := by
  unfold weightedHeight
  apply Finset.sum_subset (fun s hs => by simp only [Finset.mem_range] at hs ⊢; omega)
  intro s _ hs
  rw [Finset.mem_range, not_lt] at hs
  rw [coeff_eq_zero_of_natDegree_lt (by omega), abs_zero, zero_mul]

theorem weightedHeight_nonneg {W : ℤ} (hW : 0 ≤ W) (f : ℤ[X]) : 0 ≤ weightedHeight W f :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hW _)

theorem weightedHeight_one (W : ℤ) : weightedHeight W 1 = 1 := by
  simp [weightedHeight]

theorem weightedHeight_add_le {W : ℤ} (hW : 0 ≤ W) (f g : ℤ[X]) :
    weightedHeight W (f + g) ≤ weightedHeight W f + weightedHeight W g := by
  have hN : (f + g).natDegree < f.natDegree + g.natDegree + 1 :=
    lt_of_le_of_lt (natDegree_add_le f g) (max_lt (by omega) (by omega))
  rw [weightedHeight_eq_sum_range W hN, weightedHeight_eq_sum_range W (f := f) (N := f.natDegree + g.natDegree + 1) (by omega),
    weightedHeight_eq_sum_range W (f := g) (N := f.natDegree + g.natDegree + 1) (by omega), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [coeff_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hW _)

theorem weighted_height_neg (W : ℤ) (f : ℤ[X]) : weightedHeight W (-f) = weightedHeight W f := by
  simp [weightedHeight]

theorem weightedHeight_C_mul_le (W a : ℤ) (f : ℤ[X]) : weightedHeight W (C a * f) ≤ |a| * weightedHeight W f := by
  rw [weightedHeight_eq_sum_range W (f := C a * f) (N := f.natDegree + 1)
    (lt_of_le_of_lt (natDegree_C_mul_le a f) (by omega)), weightedHeight, Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun s _ => ?_)
  rw [coeff_C_mul, abs_mul, mul_assoc]

theorem weightedHeight_X_mul_le (W : ℤ) (f : ℤ[X]) : weightedHeight W (X * f) ≤ W * weightedHeight W f := by
  have hN : (X * f).natDegree < f.natDegree + 1 + 1 := by
    have h1 := natDegree_mul_le (p := (X : ℤ[X])) (q := f)
    have h2 : (X : ℤ[X]).natDegree ≤ 1 := natDegree_X_le
    omega
  rw [weightedHeight_eq_sum_range W hN, Finset.sum_range_succ', coeff_X_mul_zero, abs_zero, zero_mul, add_zero,
    weightedHeight, Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun s _ => ?_)
  rw [coeff_X_mul, pow_succ]
  ring

theorem weightedHeight_linear_mul_le {H c : ℤ} (hH : 0 ≤ H) (hc : |c| ≤ H) (g : ℤ[X]) :
    weightedHeight (2 * H) ((X - C c) * g) ≤ 3 * H * weightedHeight (2 * H) g := by
  have h0 := weightedHeight_nonneg (by linarith : (0 : ℤ) ≤ 2 * H) g
  have e : (X - C c) * g = X * g + C (-c) * g := by rw [C_neg]; ring
  rw [e]
  have h1 := weightedHeight_add_le (by linarith : (0 : ℤ) ≤ 2 * H) (X * g) (C (-c) * g)
  have h2 := weightedHeight_X_mul_le (2 * H) g
  have h3 := weightedHeight_C_mul_le (2 * H) (-c) g
  rw [abs_neg] at h3
  nlinarith [mul_le_mul_of_nonneg_right hc h0]

theorem weightedHeight_prod_mul_le {ι : Type*} [DecidableEq ι] {H : ℤ} (hH : 0 ≤ H) (c : ι → ℤ)
    (s : Finset ι) (hc : ∀ i ∈ s, |c i| ≤ H) (g : ℤ[X]) :
    weightedHeight (2 * H) ((∏ i ∈ s, (X - C (c i))) * g) ≤ (3 * H) ^ s.card * weightedHeight (2 * H) g := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, mul_assoc, pow_succ]
    have hs : ∀ i ∈ s, |c i| ≤ H := fun i hi => hc i (Finset.mem_insert_of_mem hi)
    calc weightedHeight (2 * H) ((X - C (c a)) * ((∏ i ∈ s, (X - C (c i))) * g))
        ≤ 3 * H * weightedHeight (2 * H) ((∏ i ∈ s, (X - C (c i))) * g) :=
          weightedHeight_linear_mul_le hH (hc a (Finset.mem_insert_self a s)) _
      _ ≤ 3 * H * ((3 * H) ^ s.card * weightedHeight (2 * H) g) :=
          mul_le_mul_of_nonneg_left (ih hs) (by linarith)
      _ = (3 * H) ^ s.card * (3 * H) * weightedHeight (2 * H) g := by ring

theorem weightedHeight_pow_mul_le {W M : ℤ} {p : ℤ[X]} (hM : 0 ≤ M)
    (hp : ∀ g, weightedHeight W (p * g) ≤ M * weightedHeight W g) (n : ℕ) (g : ℤ[X]) :
    weightedHeight W (p ^ n * g) ≤ M ^ n * weightedHeight W g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
    exact (hp _).trans (mul_le_mul_of_nonneg_left ih hM)

theorem sum_two_mul_pow_mul_pow_le {H : ℤ} (hH : 1 ≤ H) (i : ℕ) :
    ∑ n ∈ Finset.range i, (2 * H) ^ n * H ^ (i - 1 - n) ≤ (2 * H) ^ i := by
  have e := geom_sum₂_mul (2 * H) H i
  have hS : 0 ≤ ∑ n ∈ Finset.range i, (2 * H) ^ n * H ^ (i - 1 - n) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  have hHPowNonneg : 0 ≤ H ^ i := pow_nonneg (by linarith) _
  have e2 : 2 * H - H = H := by ring
  rw [e2] at e
  nlinarith [mul_le_mul_of_nonneg_left hH hS]

theorem weightedHeight_divByMonic_linear_le {H c : ℤ} (hH : 1 ≤ H) (hc : |c| ≤ H) (f : ℤ[X]) :
    weightedHeight (2 * H) (f /ₘ (X - C c)) ≤ weightedHeight (2 * H) f := by
  have hq : (f /ₘ (X - C c)).natDegree < f.natDegree + 1 := by
    rw [natDegree_divByMonic f (monic_X_sub_C c)]; omega
  rw [weightedHeight_eq_sum_range _ hq, weightedHeight]
  have step : ∀ n ∈ Finset.range (f.natDegree + 1), |(f /ₘ (X - C c)).coeff n| * (2 * H) ^ n ≤
      ∑ i ∈ Finset.range (f.natDegree + 1),
        (if n < i then |f.coeff i| * ((2 * H) ^ n * H ^ (i - 1 - n)) else 0) := by
    intro n _
    rw [coeff_divByMonic_X_sub_C]
    have e : ∑ i ∈ Finset.Icc (n + 1) f.natDegree, c ^ (i - (n + 1)) * f.coeff i =
        ∑ i ∈ (Finset.range (f.natDegree + 1)).filter (fun i => n < i), c ^ (i - (n + 1)) * f.coeff i := by
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext i
      simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
      omega
    rw [e, Finset.sum_filter]
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
      (pow_nonneg (by linarith) _)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h
    · rw [abs_mul, abs_pow]
      have h1 : |c| ^ (i - (n + 1)) ≤ H ^ (i - 1 - n) := by
        rw [show i - (n + 1) = i - 1 - n by omega]
        exact pow_le_pow_left₀ (abs_nonneg c) hc _
      have h2 : 0 ≤ |f.coeff i| := abs_nonneg _
      have h3 : 0 ≤ (2 * H) ^ n := pow_nonneg (by linarith) _
      calc |c| ^ (i - (n + 1)) * |f.coeff i| * (2 * H) ^ n
          ≤ H ^ (i - 1 - n) * |f.coeff i| * (2 * H) ^ n := by gcongr
        _ = |f.coeff i| * ((2 * H) ^ n * H ^ (i - 1 - n)) := by ring
    · simp
  calc ∑ n ∈ Finset.range (f.natDegree + 1), |(f /ₘ (X - C c)).coeff n| * (2 * H) ^ n
      ≤ ∑ n ∈ Finset.range (f.natDegree + 1), ∑ i ∈ Finset.range (f.natDegree + 1),
          (if n < i then |f.coeff i| * ((2 * H) ^ n * H ^ (i - 1 - n)) else 0) :=
        Finset.sum_le_sum step
    _ = ∑ i ∈ Finset.range (f.natDegree + 1),
          |f.coeff i| * ∑ n ∈ Finset.range i, (2 * H) ^ n * H ^ (i - 1 - n) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext n
        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
        omega
    _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i| * (2 * H) ^ i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sum_two_mul_pow_mul_pow_le hH i) (abs_nonneg _)

theorem divByMonic_mul_eq {p q : ℤ[X]} (hp : p.Monic) (hq : q.Monic) (f : ℤ[X]) :
    f /ₘ (p * q) = (f /ₘ p) /ₘ q := by
  refine (div_modByMonic_unique ((f /ₘ p) /ₘ q) (p * ((f /ₘ p) %ₘ q) + f %ₘ p) (hp.mul hq)
    ⟨?_, ?_⟩).1
  · calc p * ((f /ₘ p) %ₘ q) + f %ₘ p + p * q * ((f /ₘ p) /ₘ q)
        = f %ₘ p + p * ((f /ₘ p) %ₘ q + q * ((f /ₘ p) /ₘ q)) := by ring
      _ = f := by rw [modByMonic_add_div (f /ₘ p) q, modByMonic_add_div f p]
  · refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · by_cases h0 : (f /ₘ p) %ₘ q = 0
      · rw [h0, mul_zero, degree_zero]
        exact bot_lt_iff_ne_bot.mpr (by rw [Ne, degree_eq_bot]; exact (hp.mul hq).ne_zero)
      · apply degree_lt_degree
        rw [natDegree_mul hp.ne_zero h0, hp.natDegree_mul hq]
        have := natDegree_lt_natDegree h0 (degree_modByMonic_lt _ hq)
        omega
    · exact lt_of_lt_of_le (degree_modByMonic_lt _ hp) (degree_le_mul_left p hq.ne_zero)

theorem weightedHeight_divByMonic_prod_le {ι : Type*} [DecidableEq ι] {H : ℤ} (hH : 1 ≤ H) (c : ι → ℤ)
    (s : Finset ι) (hc : ∀ i ∈ s, |c i| ≤ H) :
    ∀ f : ℤ[X], weightedHeight (2 * H) (f /ₘ ∏ i ∈ s, (X - C (c i))) ≤ weightedHeight (2 * H) f := by
  induction s using Finset.induction_on with
  | empty => intro f; simp
  | @insert a s ha ih =>
    intro f
    rw [Finset.prod_insert ha, divByMonic_mul_eq (monic_X_sub_C _)
      (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (c i))]
    exact (ih (fun i hi => hc i (Finset.mem_insert_of_mem hi)) _).trans
      (weightedHeight_divByMonic_linear_le hH (hc a (Finset.mem_insert_self a s)) f)

theorem weightedHeight_divByMonic_pow_le {W : ℤ} {P : ℤ[X]} (hP : P.Monic)
    (h : ∀ f, weightedHeight W (f /ₘ P) ≤ weightedHeight W f) (j : ℕ) :
    ∀ f : ℤ[X], weightedHeight W (f /ₘ P ^ j) ≤ weightedHeight W f := by
  induction j with
  | zero => intro f; simp
  | succ j ih =>
    intro f
    rw [pow_succ', divByMonic_mul_eq hP (hP.pow j)]
    exact (ih _).trans (h f)

theorem abs_coeff_le_weightedHeight {W : ℤ} (hW : 1 ≤ W) (f : ℤ[X]) (i : ℕ) : |f.coeff i| ≤ weightedHeight W f := by
  rw [weightedHeight_eq_sum_range W (f := f) (N := f.natDegree + i + 1) (by omega)]
  calc |f.coeff i| ≤ |f.coeff i| * W ^ i := le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hW)
    _ ≤ _ := Finset.single_le_sum (f := fun s => |f.coeff s| * W ^ s)
        (fun s _ => mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith) _))
        (Finset.mem_range.mpr (by omega))

variable {k : ℕ} (node : Fin k → ℤ)

theorem abs_chartWitness_entry_le {H : ℕ} (hH : 1 ≤ H) (hn : ∀ v, |node v| ≤ H) (b : ℕ)
    (x y : Fin (2 * b) × Fin k) : |interpolationDigitMatrix node b x y| ≤ (4 * H : ℤ) ^ (20 * k * b) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := x.2.pos; omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by have := x.1.pos; omega⟩
  have hE : interpolationDigitMatrix node (b' + 1) x y = (nodePolyDigit node ((X - C (node y.2)) ^ (y.1 : ℕ) *
      nodePolyExcept node y.2 ^ (2 * (b' + 1))) x.1).coeff x.2 := rfl
  rw [hE]
  set f : ℤ[X] := (X - C (node y.2)) ^ (y.1 : ℕ) * nodePolyExcept node y.2 ^ (2 * (b' + 1)) with hf
  have h1 : (1 : ℤ) ≤ H := by exact_mod_cast hH
  have h0 : (0 : ℤ) ≤ H := by linarith
  have hM : (0 : ℤ) ≤ 3 * H := by linarith
  have hLinearFactorBound : ∀ v, ∀ g : ℤ[X], weightedHeight (2 * (H : ℤ)) ((X - C (node v)) * g) ≤
      3 * H * weightedHeight (2 * (H : ℤ)) g := fun v g => weightedHeight_linear_mul_le h0 (hn v) g
  have hNodeFactorBound : ∀ v, ∀ g : ℤ[X], weightedHeight (2 * (H : ℤ)) (nodePolyExcept node v * g) ≤
      (3 * H) ^ k' * weightedHeight (2 * (H : ℤ)) g := by
    intro v g
    have := weightedHeight_prod_mul_le h0 node (Finset.univ.erase v) (fun i _ => hn i) g
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel] at this
    unfold nodePolyExcept
    exact this
  have hFBound : weightedHeight (2 * (H : ℤ)) f ≤ (3 * (H : ℤ)) ^ (2 * (b' + 1) * (k' + 1)) := by
    have e : f = (X - C (node y.2)) ^ (y.1 : ℕ) * (nodePolyExcept node y.2 ^ (2 * (b' + 1)) * 1) := by
      rw [mul_one]
    rw [e]
    calc _ ≤ (3 * (H : ℤ)) ^ (y.1 : ℕ) * weightedHeight (2 * (H : ℤ)) (nodePolyExcept node y.2 ^ (2 * (b' + 1)) * 1) :=
          weightedHeight_pow_mul_le hM (hLinearFactorBound y.2) _ _
      _ ≤ (3 * (H : ℤ)) ^ (y.1 : ℕ) * (((3 * H) ^ k') ^ (2 * (b' + 1)) * weightedHeight (2 * (H : ℤ)) 1) :=
          mul_le_mul_of_nonneg_left (weightedHeight_pow_mul_le (pow_nonneg hM _) (hNodeFactorBound y.2) _ _)
            (pow_nonneg hM _)
      _ = (3 * (H : ℤ)) ^ ((y.1 : ℕ) + k' * (2 * (b' + 1))) := by
          rw [weightedHeight_one, mul_one, ← pow_mul, pow_add]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by have := y.1.isLt; nlinarith)
  have hPi : ∀ g : ℤ[X], weightedHeight (2 * (H : ℤ)) (nodePoly2 node * g) ≤
      (3 * H) ^ (k' + 1) * weightedHeight (2 * (H : ℤ)) g := by
    intro g
    have := weightedHeight_prod_mul_le h0 node Finset.univ (fun i _ => hn i) g
    rw [Finset.card_univ, Fintype.card_fin] at this
    unfold nodePoly2
    exact this
  have hNodePolyMonic : (nodePoly2 node).Monic := by
    unfold nodePoly2
    exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hDivHeightLe : ∀ g : ℤ[X], weightedHeight (2 * (H : ℤ)) (g /ₘ nodePoly2 node) ≤ weightedHeight (2 * (H : ℤ)) g := by
    intro g
    unfold nodePoly2
    exact weightedHeight_divByMonic_prod_le h1 node Finset.univ (fun i _ => hn i) g
  have hg := weightedHeight_divByMonic_pow_le hNodePolyMonic hDivHeightLe (x.1 : ℕ) f
  have hd : weightedHeight (2 * (H : ℤ)) (nodePolyDigit node f x.1) ≤
      (1 + (3 * (H : ℤ)) ^ (k' + 1)) * weightedHeight (2 * (H : ℤ)) f := by
    have e : nodePolyDigit node f x.1 = f /ₘ nodePoly2 node ^ (x.1 : ℕ) +
        -(nodePoly2 node * ((f /ₘ nodePoly2 node ^ (x.1 : ℕ)) /ₘ nodePoly2 node)) := by
      rw [nodePolyDigit, modByMonic_eq_sub_mul_div, sub_eq_add_neg]
    rw [e]
    have a1 := weightedHeight_add_le (by linarith : (0 : ℤ) ≤ 2 * H) (f /ₘ nodePoly2 node ^ (x.1 : ℕ))
      (-(nodePoly2 node * ((f /ₘ nodePoly2 node ^ (x.1 : ℕ)) /ₘ nodePoly2 node)))
    rw [weighted_height_neg] at a1
    have a2 := hPi ((f /ₘ nodePoly2 node ^ (x.1 : ℕ)) /ₘ nodePoly2 node)
    have a3 := hDivHeightLe (f /ₘ nodePoly2 node ^ (x.1 : ℕ))
    have hTripleHPowNonneg : (0 : ℤ) ≤ (3 * H) ^ (k' + 1) := pow_nonneg hM _
    nlinarith [mul_le_mul_of_nonneg_left (a3.trans hg) hTripleHPowNonneg]
  refine (abs_coeff_le_weightedHeight (by linarith : (1 : ℤ) ≤ 2 * H) _ _).trans (hd.trans ?_)
  have hFNonneg : 0 ≤ weightedHeight (2 * (H : ℤ)) f := weightedHeight_nonneg (by linarith) f
  have c1 : 1 + (3 * (H : ℤ)) ^ (k' + 1) ≤ (4 * H) ^ (k' + 1) := by
    have h5 := pow_add_pow_le hM h0 (by omega : k' + 1 ≠ 0)
    have hOneLeHPow : (1 : ℤ) ≤ (H : ℤ) ^ (k' + 1) := one_le_pow₀ h1
    have hTripleHAddH : 3 * (H : ℤ) + H = 4 * H := by ring
    rw [hTripleHAddH] at h5
    linarith
  have c2 : (3 * (H : ℤ)) ^ (2 * (b' + 1) * (k' + 1)) ≤ (4 * H) ^ (2 * (b' + 1) * (k' + 1)) :=
    pow_le_pow_left₀ hM (by linarith) _
  calc (1 + (3 * (H : ℤ)) ^ (k' + 1)) * weightedHeight (2 * (H : ℤ)) f
      ≤ (4 * (H : ℤ)) ^ (k' + 1) * (4 * H) ^ (2 * (b' + 1) * (k' + 1)) :=
        mul_le_mul c1 (hFBound.trans c2) hFNonneg (pow_nonneg (by linarith) _)
    _ = (4 * (H : ℤ)) ^ ((k' + 1) + 2 * (b' + 1) * (k' + 1)) := (pow_add _ _ _).symm
    _ ≤ (4 * (H : ℤ)) ^ (20 * (k' + 1) * (b' + 1)) :=
        pow_le_pow_right₀ (by linarith) (by nlinarith [Nat.zero_le (k' * b')])

end ZetaTheory.Probabilistic.NodeDegreeBounds.WeightedHeight
