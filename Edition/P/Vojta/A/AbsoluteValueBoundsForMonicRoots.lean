/- Reading edition
Bounds the absolute value of a monic polynomial root by the coefficient sum or a uniform
nonarchimedean bound and applies these estimates under specialization. Warning:
`hIndexWeightEq` in `alg_of_size_mono2` is an inequality between size parameters,
not an equality.
-/

module
public import P.Vojta.E.EffectiveFieldReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Field
open MvPolynomial Finset

namespace IntegralLabelHeightStatement

theorem alg_of_size_mono2 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : AlgOfSize2 g y x)
    (hg : g ≤ g') : AlgOfSize2 g' y x := by
  obtain ⟨H, hHMonic, ⟨hIndexWeightEq, hsum⟩, homogeneousEvaluation⟩ := h
  exact ⟨H, hHMonic, ⟨hIndexWeightEq.trans hg, hsum.trans (Nat.pow_le_pow_right two_pos hg)⟩, homogeneousEvaluation⟩

theorem support_card_le_of_total_degree_le8 {ι R : Type} [Fintype ι] [CommSemiring R] (P : MvPolynomial ι R) (D : ℕ)
    (hP : P.totalDegree ≤ D) : P.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  have hle : ∀ d ∈ P.support, ∀ i, d i ≤ D := fun d hd i =>
    ((monomial_le_degreeOf i hd).trans (degreeOf_le_totalDegree P i)).trans hP
  calc P.support.card ≤ (univ : Finset (ι → Fin (D + 1))).card := by
        refine card_le_card_of_injOn (fun d i => (⟨min (d i) D, by omega⟩ : Fin (D + 1)))
          (fun _ _ => mem_coe.2 (mem_univ _)) ?_
        intro d hd d' hd' heq
        ext i
        have h := congrFun heq i
        simp only [Fin.mk.injEq] at h
        have h1 := hle d hd i
        have h2 := hle d' hd' i
        omega
    _ = (D + 1) ^ Fintype.card ι := by simp

variable {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F)

theorem val_eq_phi_of_mem9 {x : K} (h : x ∈ z.A) : z.val x = z.φ ⟨x, h⟩ := by
  simp only [RationalPoint2.val, h, ↓reduceDIte]

theorem mem_and_val_add {x x' : K} (h : x ∈ z.A) (h' : x' ∈ z.A) : z.val (x + x') = z.val x + z.val x' := by
  rw [val_eq_phi_of_mem9 z h, val_eq_phi_of_mem9 z h', val_eq_phi_of_mem9 z (add_mem h h'), ← map_add]; rfl

theorem mem_and_val_mul {x x' : K} (h : x ∈ z.A) (h' : x' ∈ z.A) : z.val (x * x') = z.val x * z.val x' := by
  rw [val_eq_phi_of_mem9 z h, val_eq_phi_of_mem9 z h', val_eq_phi_of_mem9 z (mul_mem h h'), ← map_mul]; rfl

theorem val_zero2 : z.val 0 = 0 := by
  rw [val_eq_phi_of_mem9 z (zero_mem _), ← map_zero z.φ]; rfl

theorem val_one2 : z.val 1 = 1 := by
  rw [val_eq_phi_of_mem9 z (one_mem _), ← map_one z.φ]; rfl

theorem val_pow_of_mem {x : K} (h : x ∈ z.A) (n : ℕ) : z.val (x ^ n) = z.val x ^ n := by
  rw [val_eq_phi_of_mem9 z h, val_eq_phi_of_mem9 z (pow_mem h n), ← map_pow]; rfl

theorem val_sum_of_mem4 {α : Type} (s : Finset α) (f : α → K) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [val_zero2]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, mem_and_val_add z (h a (mem_insert_self a s))
      (sum_mem fun i hi => h i (mem_insert_of_mem hi)), ih fun i hi => h i (mem_insert_of_mem hi)]

theorem val_prod_of_mem {α : Type} (s : Finset α) (f : α → K) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∏ i ∈ s, f i) = ∏ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [val_one2]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, mem_and_val_mul z (h a (mem_insert_self a s))
      (prod_mem fun i hi => h i (mem_insert_of_mem hi)), ih fun i hi => h i (mem_insert_of_mem hi)]

theorem abs_sum_le_of_nonarchimedean {α : Type} (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) {M : ℝ} (hM : 0 ≤ M)
    (s : Finset α) (f : α → F) (h : ∀ i ∈ s, w (f i) ≤ M) : w (∑ i ∈ s, f i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (hw _ _).trans (max_le (h a (mem_insert_self a s)) (ih fun i hi => h i (mem_insert_of_mem hi)))

theorem le_of_succ_pow_le_mul_pow {x M : ℝ} (m : ℕ) (hM : 1 ≤ M) (h : 1 < x → x ^ (m + 1) ≤ M * x ^ m) : x ≤ M := by
  by_contra hx
  replace hx := not_le.1 hx
  have h1 : 1 < x := hM.trans_lt hx
  have hp : 0 < x ^ m := pow_pos (zero_lt_one.trans h1) m
  have := h h1
  rw [pow_succ'] at this
  nlinarith [mul_lt_mul_of_pos_right hx hp]

theorem abs_pow_eq_abs_lower_sum2 (w : AbsoluteValue F ℝ) (m : ℕ) (c : ℕ → F) (x : F)
    (h : x ^ (m + 1) + ∑ k ∈ range (m + 1), c k * x ^ k = 0) :
    w x ^ (m + 1) = w (∑ k ∈ range (m + 1), c k * x ^ k) := by
  rw [← map_pow, eq_neg_of_add_eq_zero_left h, w.map_neg]

theorem abs_root_le_max_one_coeff_sum (w : AbsoluteValue F ℝ) (n : ℕ) (c : ℕ → F) (x : F)
    (h : x ^ n + ∑ k ∈ range n, c k * x ^ k = 0) : w x ≤ max 1 (∑ k ∈ range n, w (c k)) := by
  obtain _ | m := n
  · simp at h
  refine le_of_succ_pow_le_mul_pow m (le_max_left _ _) fun h1 => ?_
  rw [abs_pow_eq_abs_lower_sum2 w m c x h]
  calc w (∑ k ∈ range (m + 1), c k * x ^ k) ≤ ∑ k ∈ range (m + 1), w (c k) * w x ^ m := by
        refine (w.sum_le _ _).trans (sum_le_sum fun k hk => ?_)
        rw [map_mul, map_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le (Nat.lt_succ_iff.1 (mem_range.1 hk)))
          (w.nonneg _)
    _ = (∑ k ∈ range (m + 1), w (c k)) * w x ^ m := by rw [sum_mul]
    _ ≤ max 1 (∑ k ∈ range (m + 1), w (c k)) * w x ^ m :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (w.nonneg _) _)

theorem abs_root_le_of_nonarchimedean (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) (n : ℕ) (c : ℕ → F) (x : F)
    (h : x ^ n + ∑ k ∈ range n, c k * x ^ k = 0) {M : ℝ} (hM : 1 ≤ M) (hc : ∀ k ∈ range n, w (c k) ≤ M) :
    w x ≤ M := by
  obtain _ | m := n
  · simp at h
  refine le_of_succ_pow_le_mul_pow m hM fun h1 => ?_
  rw [abs_pow_eq_abs_lower_sum2 w m c x h]
  refine abs_sum_le_of_nonarchimedean w hw (by positivity) _ _ fun k hk => ?_
  rw [map_mul, map_pow]
  exact mul_le_mul (hc k hk) (pow_le_pow_right₀ h1.le (Nat.lt_succ_iff.1 (mem_range.1 hk)))
    (pow_nonneg (w.nonneg _) _) (zero_le_one.trans hM)

theorem succ_pow_succ_and_growth_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : (G g + 1) ^ (g + 1) ≤ G' g ∧ G g ≤ G' g := by
  obtain ⟨⟨-, hPowLe79⟩, hLAux⟩ := hL
  have hAddTwoLe : ∀ b, b + 2 ≤ G b := fun b => (Nat.le_self_pow (by omega) (b + 2)).trans (hPowLe79 b)
  have h2 : G (G g) ≤ G' g := by
    have hIterSplit : G^[99] g = G^[97] (G^[2] g) := Function.iterate_add_apply G 97 2 g
    have hle : id ≤ G^[97] := Function.id_le_iterate_of_id_le (fun b => (Nat.le_add_right b 2).trans (hAddTwoLe b)) 97
    exact (hle (G^[2] g)).trans (hIterSplit ▸ hLAux g)
  refine ⟨le_trans ?_ ((hPowLe79 (G g)).trans h2), le_trans ?_ h2⟩
  · calc (G g + 1) ^ (g + 1) ≤ (G g + 2) ^ (g + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by have := hAddTwoLe g; omega)
  · have := hAddTwoLe (G g); omega

end IntegralLabelHeightStatement

open IntegralLabelHeightStatement in
theorem label_height_of_monic_relation : IntegralLabelHeightStatement := by
  classical
  intro G G' hL hS E g γ ι _ _ c y ρ hc hy hρ hint
  obtain ⟨W, hWMonic, hIndexWeightEq, hCoeffSpec, homogeneousEvaluation⟩ := hS.2.2.2.2.2.2.2.2.2.2.1 E g γ ι c y ρ hc hy hρ hint
  obtain ⟨hPowLe79, hGrowth⟩ := succ_pow_succ_and_growth_le_lift hL g
  set n := W.natDegree with hn
  set b : ℕ → (ι →₀ ℕ) → E.K := fun k a => ((W.coeff k).coeff a : E.K) with hb
  set S : Finset E.K := (range n).biUnion fun k => (W.coeff k).support.image (b k) with hS4
  set N : ℕ := ∑ k ∈ range n, (W.coeff k).support.card with hNSpec
  have hN : N + 1 ≤ (G g + 1) ^ (g + 1) := by
    have hX : 1 ≤ (G g + 1) ^ g := Nat.one_le_pow _ _ (by omega)
    have hNLe : N ≤ n * (G g + 1) ^ g := by
      refine (sum_le_sum fun k _ => (support_card_le_of_total_degree_le8 _ _ (hCoeffSpec k).1).trans
        (Nat.pow_le_pow_right (by omega) hy.2.1)).trans ?_
      rw [sum_const, card_range, smul_eq_mul]
    calc N + 1 ≤ n * (G g + 1) ^ g + (G g + 1) ^ g := add_le_add hNLe hX
      _ ≤ G g * (G g + 1) ^ g + (G g + 1) ^ g := by gcongr
      _ = (G g + 1) ^ (g + 1) := by rw [pow_succ]; ring
  have hbMem : ∀ k ∈ range n, ∀ a ∈ (W.coeff k).support, b k a ∈ S := fun k hk a ha =>
    mem_biUnion.2 ⟨k, hk, mem_image_of_mem _ ha⟩
  refine ⟨S, ⟨(card_biUnion_le.trans (sum_le_sum fun k _ => card_image_le)).trans (by omega), fun x hx => ?_⟩,
    fun x hx => ?_, ?_⟩
  · obtain ⟨k, -, hx⟩ := mem_biUnion.1 hx
    obtain ⟨a, -, rfl⟩ := mem_image.1 hx
    exact alg_of_size_mono2 ((hCoeffSpec k).2 a) hGrowth
  · obtain ⟨k, -, hx⟩ := mem_biUnion.1 hx
    obtain ⟨a, -, rfl⟩ := mem_image.1 hx
    exact SetLike.coe_mem _
  intro F _ z hSA hyA hRhoMem w μ hμ hRatioBound10 hMuSpec
  have hrel : ρ ^ n + ∑ k ∈ range n, (∑ a ∈ (W.coeff k).support, b k a * ∏ i, y i ^ a i) * ρ ^ k = 0 := by
    have h := homogeneousEvaluation
    rw [Polynomial.eval₂_eq_sum_range, sum_range_succ, ← hn, hWMonic.coeff_natDegree, map_one, one_mul,
      add_comm] at h
    rw [← h]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_def, eval₂_eq', hb]
    rfl
  have hMonoMem : ∀ a : ι →₀ ℕ, ∏ i, y i ^ a i ∈ z.A := fun a => prod_mem fun i _ => pow_mem (hyA i) _
  have hbMemA : ∀ k ∈ range n, ∀ a ∈ (W.coeff k).support, b k a ∈ z.A := fun k hk a ha => hSA _ (hbMem k hk a ha)
  have hCoeffMem : ∀ k ∈ range n, (∑ a ∈ (W.coeff k).support, b k a * ∏ i, y i ^ a i) ∈ z.A := fun k hk =>
    sum_mem fun a ha => mul_mem (hbMemA k hk a ha) (hMonoMem a)
  set cF : ℕ → F := fun k => ∑ a ∈ (W.coeff k).support, z.val (b k a) * ∏ i, z.val (y i) ^ a i with hcF
  have hValRel : z.val ρ ^ n + ∑ k ∈ range n, cF k * z.val ρ ^ k = 0 := by
    rw [← val_zero2 z, ← hrel, mem_and_val_add z (pow_mem hRhoMem n) (sum_mem fun k hk => mul_mem (hCoeffMem k hk) (pow_mem hRhoMem k)),
      val_pow_of_mem z hRhoMem, val_sum_of_mem4 z _ _ fun k hk => mul_mem (hCoeffMem k hk) (pow_mem hRhoMem k)]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [mem_and_val_mul z (hCoeffMem k hk) (pow_mem hRhoMem k), val_pow_of_mem z hRhoMem,
      val_sum_of_mem4 z _ _ fun a ha => mul_mem (hbMemA k hk a ha) (hMonoMem a)]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    rw [mem_and_val_mul z (hbMemA k hk a ha) (hMonoMem a), val_prod_of_mem z _ _ fun i _ => pow_mem (hyA i) _]
    congr 1
    exact prod_congr rfl fun i _ => (val_pow_of_mem z (hyA i) _).symm
  have hbVal : ∀ k ∈ range n, ∀ a ∈ (W.coeff k).support,
      w (z.val (b k a) * ∏ i, z.val (y i) ^ a i) ≤ μ := by
    intro k hk a ha
    rw [map_mul, map_prod]
    calc w (z.val (b k a)) * ∏ i, w (z.val (y i) ^ a i) ≤ μ * 1 := by
          refine mul_le_mul (hRatioBound10 _ (hbMem k hk a ha)) (prod_le_one₀ (fun i _ => w.nonneg _) fun i _ => ?_)
            (prod_nonneg fun i _ => w.nonneg _) (zero_le_one.trans hμ)
          rw [map_pow]
          exact pow_le_one₀ (w.nonneg _) (hMuSpec i)
      _ = μ := mul_one μ
  refine ⟨?_, fun hw => abs_root_le_of_nonarchimedean w hw n cF _ hValRel hμ fun k hk =>
    abs_sum_le_of_nonarchimedean w hw (zero_le_one.trans hμ) _ _ (hbVal k hk)⟩
  have hsum : ∑ k ∈ range n, w (cF k) ≤ N * μ := by
    calc ∑ k ∈ range n, w (cF k) ≤ ∑ k ∈ range n, ((W.coeff k).support.card : ℝ) * μ := by
          refine sum_le_sum fun k hk => (w.sum_le _ _).trans ((sum_le_sum (hbVal k hk)).trans ?_)
          rw [sum_const, nsmul_eq_mul]
      _ = N * μ := by rw [← sum_mul, hNSpec]; push_cast; rfl
  have hNSuccLe : ((N : ℝ) + 1) ≤ G' g := by exact_mod_cast hN.trans hPowLe79
  calc w (z.val ρ) ≤ max 1 (∑ k ∈ range n, w (cF k)) := abs_root_le_max_one_coeff_sum w n cF _ hValRel
    _ ≤ (N + 1) * μ := max_le (by nlinarith [N.cast_nonneg (α := ℝ)]) (by nlinarith)
    _ ≤ G' g * μ := mul_le_mul_of_nonneg_right hNSuccLe (zero_le_one.trans hμ)

end ArithmeticCore.V.Vojta.Field
