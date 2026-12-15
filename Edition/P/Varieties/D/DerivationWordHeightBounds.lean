/- Reading edition
Bounds absolute values of derivation-word sums under nonarchimedean absolute values via
change of derivation basis and filtration powers, then sums logs over places to derive a
contradiction.
-/

import Mathlib
set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.K.DerivationWordHeightBounds
open Matrix
variable {k E L J : Type} [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L] {r n : ℕ}

def dyadicScale (θ : Fin r → Derivation k L L) (b : J → L) (w : List (Fin r)) : J → L := fun j => w.foldr (fun i f => θ i f) (b j)
def toFamily2 (θ : Fin r → Derivation k L L) (b : J → L) (m : ℕ) : Submodule L (J → L) := Submodule.span L (dyadicScale θ b '' {w | w.length < m})

theorem exists_power_series_correction {θ : Fin r → Derivation k L L} {b : J → L} {m : ℕ} (i : Fin r) {P : J → L} (h : P ∈ toFamily2 θ b m) :
    (fun j => θ i (P j)) ∈ toFamily2 θ b (m + 1) := by
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨w, p, rfl⟩ := h
    exact Submodule.subset_span ⟨i :: w, Nat.succ_lt_succ p, rfl⟩
  | zero => convert Submodule.zero_mem _ using 1; ext j; simp
  | add x y _ _ p q => convert Submodule.add_mem _ p q using 1; ext j; simp
  | smul g x h p =>
    have : x ∈ toFamily2 θ b (m + 1) := Submodule.span_mono (Set.image_mono fun w p => Nat.lt_succ_of_lt p) h
    convert Submodule.add_mem _ (Submodule.smul_mem _ g p) (Submodule.smul_mem _ (θ i g) this) using 1
    ext j; simp [mul_comm]

theorem cm_field_properties (θ ζ : Fin r → Derivation k L L) (c : Matrix (Fin r) (Fin r) L) (h : ∀ i f, ζ i f = ∑ j, c i j * θ j f) (b : J → L)
    (g : L) (m : ℕ) (I : Fin m → Fin r) :
    dyadicScale ζ (g • b) (List.ofFn I) - ∑ K : Fin m → Fin r, (g * ∏ s, c (I s) (K s)) • dyadicScale θ b (List.ofFn K) ∈ toFamily2 θ b m := by
  induction m with
  | zero => convert Submodule.zero_mem _ using 1; ext j; simp [dyadicScale]
  | succ m ih =>
    have z : ∀ P ∈ toFamily2 θ b m, (fun j => ζ (I 0) (P j)) ∈ toFamily2 θ b (m + 1) := fun P p => by
      convert Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (c (I 0) i) (exists_power_series_correction i p) using 1
      ext j; simp [h]
    have e : ∀ G f, ζ (I 0) (G * f) = ∑ i, G * c (I 0) i * θ i f + ζ (I 0) G * f := fun G f => by
      rw [Derivation.leibniz, h _ f, smul_eq_mul, smul_eq_mul, Finset.mul_sum, mul_comm f]
      simp only [mul_assoc]
    convert Submodule.add_mem _ (z _ (ih fun s => I s.succ)) (Submodule.sum_mem _ fun (K : Fin m → Fin r) (_ : K ∈ Finset.univ) =>
      Submodule.smul_mem _ (ζ (I 0) (g * ∏ s : Fin m, c (I s.succ) (K s)))
        (Submodule.subset_span ⟨List.ofFn (n := m) K, by simp, rfl⟩)) using 1
    ext j
    rw [← (Fin.consEquiv fun _ => Fin r).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_sum]
    simp only [e _ (dyadicScale _ _ _ _), Finset.sum_add_distrib]
    simp only [dyadicScale, List.ofFn_succ, List.foldr_cons, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_succ,
      mul_assoc, mul_left_comm (c (I 0) _)]
    ring

theorem abs_sum_le_of_nonarch {v : AbsoluteValue L ℝ} (hAtom : IsNonarchimedean v) {ι : Type} [Fintype ι] {f : ι → L} {ρ : ℝ} (h0 : 0 ≤ ρ)
    (h : ∀ i, v (f i) ≤ ρ) : v (∑ i, f i) ≤ ρ :=
  Finset.sum_induction f (fun x => v x ≤ ρ) (fun a b p q => (hAtom a b).trans (max_le p q)) (by simpa using h0) fun i _ => h i

theorem compare_of_coordinate_dependence [Fintype J] {v : AbsoluteValue L ℝ} (hAtom : IsNonarchimedean v) (F : Subfield L) (ξ : Fin n → Derivation k L L)
    (sub : ∀ a, algebraMap E L a ∈ F) (keep : ∀ j, ∀ a ∈ F, ξ j a ∈ F ∧ (v a ≤ 1 → v (ξ j a) ≤ 1))
    (η : Fin r → Derivation k E E) (c : Matrix (Fin r) (Fin r) L) (hc : c.det ≠ 0)
    (localShiftPoint : ∀ i, ∃ κ : Fin n → L, (∀ j, κ j ∈ F ∧ v (κ j) ≤ 1) ∧
      ∀ a, ∑ j, κ j * ξ j (algebraMap E L a) = ∑ j, c i j * algebraMap E L (η j a))
    (a b : J → E) (t : E) (t0 : t ≠ 0) (ha : ∀ j, v (algebraMap E L (a j)) ≤ v (algebraMap E L t))
    (hb : ∀ j, v (algebraMap E L (b j)) ≤ v (algebraMap E L t)) (m : ℕ)
    (transfer_coefficient_sum_vanishing : ∀ w : List (Fin r), w.length < m → ∑ j, a j * w.foldr (fun i f => η i f) (b j) = 0) (I : Fin m → Fin r) :
    v (∑ K : Fin m → Fin r, (∏ s, c (I s) (K s)) * algebraMap E L (∑ j, a j * (List.ofFn K).foldr (fun i f => η i f) (b j))) ≤
      v (algebraMap E L t) ^ 2 := by
  choose κ hκ hl using localShiftPoint
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Fin r → Derivation k L L, ∀ i f, ζ i f = ∑ j, κ i j * ξ j f :=
    ⟨fun i => ∑ j, κ i j • ξ j, fun i f => by simp⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : Fin r → Derivation k L L, ∀ f, (fun i => θ i f) = c⁻¹ *ᵥ fun i => ζ i f :=
    ⟨fun i => ∑ j, c⁻¹ i j • ζ j, fun f => by ext i; simp [mulVec, dotProduct]⟩
  have h1 : ∀ i f, ζ i f = ∑ j, c i j * θ j f := fun i f => by
    have := congrFun (congrArg (c *ᵥ ·) (hθ f)) i
    simp only [mulVec_mulVec, mul_nonsing_inv c hc.isUnit, one_mulVec] at this
    exact this.symm
  have h2 : ∀ i f, θ i (algebraMap E L f) = algebraMap E L (η i f) := fun i f => by
    have := hθ (algebraMap E L f)
    rw [show (fun i => ζ i (algebraMap E L f)) = c *ᵥ fun j => algebraMap E L (η j f) from funext fun i => (hζ i _).trans (hl i f),
      mulVec_mulVec, nonsing_inv_mul c hc.isUnit, one_mulVec] at this
    exact congrFun this i
  have h3 : ∀ w : List (Fin r), (fun j => algebraMap E L (a j)) ⬝ᵥ dyadicScale θ (fun j => algebraMap E L (b j)) w =
      algebraMap E L (∑ j, a j * w.foldr (fun i f => η i f) (b j)) := fun w => by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    congr 1
    induction w with
    | nil => rfl
    | cons i w ih => exact (congrArg (θ i) ih).trans (h2 i _)
  have h4 : ∀ (w : List (Fin r)), ∀ f ∈ F, v f ≤ 1 → w.foldr (fun i f => ζ i f) f ∈ F ∧ v (w.foldr (fun i f => ζ i f) f) ≤ 1 :=
    fun w f p q => by
    induction w with
    | nil => exact ⟨p, q⟩
    | cons i w ih =>
      rw [List.foldr_cons, hζ]
      exact ⟨F.sum_mem fun j _ => F.mul_mem (hκ i j).1 (keep j _ ih.1).1, abs_sum_le_of_nonarch hAtom zero_le_one fun j => by
        rw [v.map_mul]; exact (mul_le_of_le_one_left (v.nonneg _) (hκ i j).2).trans ((keep j _ ih.1).2 ih.2)⟩
  have h5 : ∀ P ∈ toFamily2 θ (fun j => algebraMap E L (b j)) m, (fun j => algebraMap E L (a j)) ⬝ᵥ P = 0 := fun P p => by
    induction p using Submodule.span_induction with
    | mem x h =>
      obtain ⟨w, p, rfl⟩ := h
      rw [h3, transfer_coefficient_sum_vanishing w p, map_zero]
    | zero => simp
    | add x y _ _ p q => rw [dotProduct_add, p, q, add_zero]
    | smul g x h p => rw [dotProduct_smul, p, smul_zero]
  have ten_pow_eight_le_T : 0 < v (algebraMap E L t) := v.pos ((map_ne_zero _).2 t0)
  have h6 := h5 _ (cm_field_properties θ ζ c h1 _ (algebraMap E L t)⁻¹ m I)
  rw [dotProduct_sub, sub_eq_zero, dotProduct_sum] at h6
  simp only [dotProduct_smul, h3, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at h6
  have h7 := congrArg v h6
  rw [v.map_mul, map_inv₀, eq_inv_mul_iff_mul_eq₀ ten_pow_eight_le_T.ne'] at h7
  rw [← h7, sq]
  refine mul_le_mul_of_nonneg_left (abs_sum_le_of_nonarch hAtom ten_pow_eight_le_T.le fun j => ?_) ten_pow_eight_le_T.le
  rw [v.map_mul]
  refine (mul_le_of_le_one_right (v.nonneg _) (h4 _ _ (F.mul_mem (F.inv_mem (sub t)) (sub (b j))) ?_).2).trans (ha j)
  rw [v.map_mul, map_inv₀, inv_mul_le_iff₀ ten_pow_eight_le_T, mul_one]
  exact hb j

omit [Algebra k L] in
theorem scale2 {v : AbsoluteValue L ℝ} (hAtom : IsNonarchimedean v) (hk : ∀ c : k, v (algebraMap E L (algebraMap k E c)) ≤ 1)
    {ι : Type} (y : ι → E) {ρ : ℝ} (h0 : 0 ≤ ρ) (h : ∀ i, v (algebraMap E L (y i)) ≤ ρ) {N : ℕ} {a : E}
    (p : a ∈ Submodule.span k (Set.range y) ^ N) : v (algebraMap E L a) ≤ ρ ^ N := by
  have s : ∀ a ∈ Submodule.span k (Set.range y), v (algebraMap E L a) ≤ ρ := fun a p => by
    induction p using Submodule.span_induction with
    | mem x q => obtain ⟨i, rfl⟩ := q; exact h i
    | zero => simpa using h0
    | add x y _ _ p q => rw [map_add]; exact (hAtom _ _).trans (max_le p q)
    | smul g x _ p => rw [Algebra.smul_def, map_mul, v.map_mul]; exact (mul_le_of_le_one_left (v.nonneg _) (hk g)).trans p
  induction p using Submodule.pow_induction_on_left' with
  | algebraMap c => simpa using hk c
  | add x y i _ _ p q => rw [map_add]; exact (hAtom _ _).trans (max_le p q)
  | mem_mul x q i y _ p => rw [map_mul, v.map_mul, pow_succ']; exact mul_le_mul (s x q) p (v.nonneg _) h0

theorem jacobson_etale_lifts_localize [Fintype J] {v : AbsoluteValue L ℝ} (hAtom : IsNonarchimedean v) (F : Subfield L) (ξ : Fin n → Derivation k L L)
    (sub : ∀ a, algebraMap E L a ∈ F) (keep : ∀ j, ∀ a ∈ F, ξ j a ∈ F ∧ (v a ≤ 1 → v (ξ j a) ≤ 1))
    (η : Fin r → Derivation k E E) (c : Matrix (Fin r) (Fin r) L) (hc : c.det ≠ 0)
    (localShiftPoint : ∀ i, ∃ κ : Fin n → L, (∀ j, κ j ∈ F ∧ v (κ j) ≤ 1) ∧
      ∀ a, ∑ j, κ j * ξ j (algebraMap E L a) = ∑ j, c i j * algebraMap E L (η j a))
    (hk : ∀ c : k, v (algebraMap E L (algebraMap k E c)) ≤ 1) {l : ℕ} (y : Fin (l + 1) → E) (h1 : 1 ≤ ⨆ i, v (algebraMap E L (y i)))
    {N : ℕ} (a b : J → E) (hab : ∀ j, a j ∈ Submodule.span k (Set.range y) ^ N ∧ b j ∈ Submodule.span k (Set.range y) ^ N) (m : ℕ)
    (transfer_coefficient_sum_vanishing : ∀ w : List (Fin r), w.length < m → ∑ j, a j * w.foldr (fun i f => η i f) (b j) = 0) (I : Fin m → Fin r) :
    v (∑ K : Fin m → Fin r, (∏ s, c (I s) (K s)) * algebraMap E L (∑ j, a j * (List.ofFn K).foldr (fun i f => η i f) (b j))) ≤
      ((⨆ i, v (algebraMap E L (y i))) ^ N) ^ 2 := by
  obtain ⟨i, e⟩ := exists_eq_ciSup_of_finite (f := fun i => v (algebraMap E L (y i)))
  have le := fun i => le_ciSup (f := fun i => v (algebraMap E L (y i))) (Set.finite_range _).bddAbove i
  have prodB := zero_le_one.trans h1
  have e' : v (algebraMap E L (y i ^ N)) = (⨆ i, v (algebraMap E L (y i))) ^ N := by rw [map_pow, map_pow, ← e]
  rw [← e']
  refine compare_of_coordinate_dependence hAtom F ξ sub keep η c hc localShiftPoint a b _ (pow_ne_zero _ fun q => ?_) (fun j => (scale2 hAtom hk _ prodB le (hab j).1).trans_eq e'.symm)
    (fun j => (scale2 hAtom hk _ prodB le (hab j).2).trans_eq e'.symm) m transfer_coefficient_sum_vanishing I
  have := h1.trans_eq e.symm
  rw [q, map_zero, map_zero] at this
  exact absurd this (by norm_num)

theorem toFinsupp2 {P : Type} (M H : P → ℝ) (N : ℕ) (h0 : ∀ p, 0 ≤ M p) (h1 : ∀ p, 1 ≤ H p) (h : ∀ p, M p ≤ (H p ^ N) ^ 2)
    (f : {p | 1 < H p}.Finite) : ∑ᶠ p, Real.log (M p) ≤ 2 * N * ∑ᶠ p, Real.log (H p) := by
  have l := fun p => Real.log_nonneg (h1 p)
  by_cases c : (Function.support fun p => Real.log (M p)).Finite
  · rw [mul_finsum]
    refine finsum_le_finsum c (f.subset fun p q => (h1 p).lt_of_ne fun e => q (by simp [← e])) fun p => ?_
    rcases (h0 p).eq_or_lt with e | e
    · have := l p
      simp only [← e, Real.log_zero]
      positivity
    · refine (Real.log_le_log e (h p)).trans_eq ?_
      simp [mul_assoc]
  · rw [finsum_of_infinite_support c]
    have := finsum_nonneg l
    positivity
theorem discriminant_estimates_le_bound {ε H : ℝ} {N m : ℕ} (e : 0 < ε) (h : ⌈2 * H / ε⌉₊ * N < m) (l : ε * m ≤ 2 * N * H) : False := by
  have a := (div_le_iff₀ e).1 (Nat.le_ceil (2 * H / ε))
  have b : (⌈2 * H / ε⌉₊ * N : ℝ) < m := by exact_mod_cast h
  nlinarith [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α := ℝ) N), mul_lt_mul_of_pos_left b e]
end ProjectiveVarieties2.K.DerivationWordHeightBounds
