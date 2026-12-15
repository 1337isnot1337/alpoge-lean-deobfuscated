/- Reading edition
Treats type D Cartan matrices of rank at least four using explicit index reflections,
embedded type A blocks and parity colorings to show minuscule weight sets reduce to a
weight system.
-/

import P.PureShimura.C.CartanTypesABCE8Reduction

set_option autoImplicit false
namespace PureShimura2.LieFrameReduction.T
open Matrix Finset PureShimura2.LT.R
attribute [-simp] zsmul_eq_mul
variable {n : ℕ}

def lam (n : ℕ) (i : Fin 2) : Fin (n + 1 + 3) → ℤ := fun k => if i.1 = 1 ∧ n % 2 = 0 ∧ k.1 = n + 3 then -1 else 1
def typeDSpinNode (n : ℕ) (i : Fin 2) : Fin (n + 1 + 3) := ⟨if i.1 = 1 ∧ n % 2 = 0 then n + 2 else n + 3, by split_ifs <;> omega⟩
def typeDEmbed (n : ℕ) (i : Fin 2) (a : Fin (n + 3)) : Fin (n + 1 + 3) :=
  ⟨if i.1 = 1 ∧ n % 2 = 0 ∧ a.1 = n + 2 then n + 3 else a, by split_ifs <;> omega⟩
abbrev InEvenRange (k : Fin (n + 1 + 3)) : Prop := 1 ≤ k.1 ∧ k.1 ≤ (n + 3) / 2 * 2
def periodPoint2 (k : Fin (n + 1 + 3)) : Fin (n + 1 + 3) := ⟨if InEvenRange k then (n + 3) / 2 * 2 + 1 - k else k, by unfold InEvenRange; split_ifs <;> omega⟩
def toFamily2 (n : ℕ) (s : ℤ) : Fin (n + 1 + 3) → ℤ := fun k => if k.1 = 0 then s else if k.1 % 2 = 1 then 1 else -1
def IsHalfImage (y : IntVector (n + 1 + 3)) (ξ : Fin (n + 1 + 3) → ℤ) : Prop :=
  normProduct (n + 1) *ᵥ ξ = (2 : ℤ) • y ∧ (ξ = 0 ∨ ξ = Pi.single 0 2 ∨ ξ = toFamily2 n 1 ∨ ξ = toFamily2 n (-1))
theorem normProduct_mulVec_apply (ξ : Fin (n + 1 + 3) → ℤ) (a : Fin (n + 1 + 3)) : (normProduct (n + 1) *ᵥ ξ) a =
    ξ ⟨min a (n + 2), by omega⟩ + (if a.1 = n + 3 then 1 else -1) * ξ ⟨min (a + 1) (n + 3), by omega⟩ := by
  change (_ + _) ⬝ᵥ ξ = _
  rw [add_dotProduct, single_dotProduct, single_dotProduct, one_mul]
theorem reflectIndex_involutive (k : Fin (n + 1 + 3)) : periodPoint2 (periodPoint2 k) = k ∧ (InEvenRange (periodPoint2 k) ↔ InEvenRange k) ∧ (InEvenRange k → periodPoint2 k ≠ k) := by
  simp only [periodPoint2, InEvenRange, Fin.ext_iff, ne_eq]
  split_ifs <;> omega
theorem exists_decoded_representative (h : ExpansionTermIndex (CartanMatrix.D (n + 1 + 3))) (x : IntVector (n + 1 + 3)) : ∃ y ∈ {y | ∃ ξ, IsHalfImage y ξ}, RootLatticeCongruent (CartanMatrix.D (n + 1 + 3)) x y := by
  obtain ⟨e, hSpans⟩ := cartanD_factorization (n + 1)
  rw [e] at h ⊢
  obtain ⟨P, p1, -⟩ := exists_int_mul_isIntegral (O := fun _ _ => False) (fun _ _ _ a => a.elim) ⟨h.two, h.pos, .rfl⟩ 0 hSpans
  have k : ∀ ξ η : Fin (n + 1 + 3) → ℤ, P *ᵥ x = ξ + (2 : ℤ) • η → Even (∑ i, η i) → (ξ = 0 ∨ ξ = Pi.single 0 2 ∨ ξ = toFamily2 n 1 ∨ ξ = toFamily2 n (-1)) →
      ∃ y ∈ {y | ∃ ξ, IsHalfImage y ξ}, RootLatticeCongruent (normProduct (n + 1) * (normProduct (n + 1))ᵀ) x y := fun ξ η a ⟨c, b⟩ d => by
    obtain ⟨v, q⟩ : η ∈ LinearMap.range (normProduct (n + 1)).vecMulLinear := by
      convert (LinearMap.range (normProduct (n + 1)).vecMulLinear).add_mem (sum_mem fun i (_ : i ∈ univ) =>
        Submodule.smul_mem _ (η i) (hSpans i 0).2) (Submodule.smul_mem _ c (hSpans 0 0).1)
      simp only [smul_sub, sum_sub_distrib, ← sum_smul, b, ← pi_eq_sum_univ' η]
      module
    exact ⟨x - normProduct (n + 1) *ᵥ η, ⟨ξ, by rw [smul_sub, ← p1, a, mulVec_add, mulVec_smul, add_sub_cancel_right], d⟩, v, by
      rw [sub_sub_cancel, ← mulVec_mulVec, mulVec_transpose, ← q]; rfl⟩
  have hAddSingleTwo : ∀ ξ xiShift : Fin (n + 1 + 3) → ℤ, xiShift = ξ + Pi.single 0 2 → (∀ i, ξ i % 2 = (P *ᵥ x) 0 % 2) → _ → _ → _ := fun ξ xiShift a b c d => by
    have q : P *ᵥ x = ξ + (2 : ℤ) • fun i => ((P *ᵥ x) i - ξ i) / 2 := funext fun i => by
      obtain ⟨v, q⟩ := (hSpans i 0).2
      have := dotProduct_mulVec v (normProduct (n + 1)) (P *ᵥ x)
      have := b i
      simp only [p1, q, sub_dotProduct, single_dotProduct, dotProduct_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
      omega
    generalize (fun i => ((P *ᵥ x) i - ξ i) / 2) = η at q
    exact (Int.even_or_odd _).elim (k ξ η q · c) fun o => k xiShift (η - Pi.single 0 1) (by
      rw [q, a, smul_sub, ← Pi.single_smul]; simp) (by simpa [sum_sub_distrib] using o.sub_odd odd_one) d
  rcases Int.emod_two_eq_zero_or_one ((P *ᵥ x) 0) with q | q
  · exact hAddSingleTwo 0 _ (zero_add _).symm (fun _ => q.symm) (.inl rfl) (.inr (.inl rfl))
  exact hAddSingleTwo (toFamily2 n (-1)) (toFamily2 n 1) (funext fun i => by by_cases q : i = 0 <;> simp [toFamily2, q]) (fun i => by
    unfold toFamily2; split_ifs <;> omega) (.inr (.inr (.inr rfl))) (.inr (.inr (.inl rfl)))
theorem complex_rho_grade_one_blocks : ∀ i, (CartanMatrix.D (n + 1 + 3)).submatrix (typeDEmbed n i) (typeDEmbed n i) = CartanMatrix.A (n + 3) := fun i => Matrix.ext fun a b => by
  simp only [CartanMatrix.D, CartanMatrix.A, typeDEmbed, submatrix_apply, of_apply, Fin.ext_iff]
  split_ifs <;> omega
theorem complex_rho_grade_two_blocks : ∀ i, univ.image (typeDEmbed n i) = univ.erase (typeDSpinNode n i) := fun i => Finset.ext fun k => by
  simp only [mem_image, mem_erase, mem_univ, true_and, and_true, typeDEmbed, typeDSpinNode, ne_eq, Fin.ext_iff]
  exact ⟨fun ⟨a, q⟩ => by split_ifs at * <;> omega, fun q => ⟨⟨min k (n + 2), by omega⟩, by dsimp only; split_ifs at * <;> omega⟩⟩
theorem typeD_parity_coloring_bipartite : ∀ i j, i ≠ j → CartanMatrix.D (n + 1 + 3) i j ≠ 0 → (i ∈ ({i | min i.1 (n + 2) % 2 = 0} : Finset (Fin (n + 1 + 3))) ↔
    j ∉ ({i | min i.1 (n + 2) % 2 = 0} : Finset (Fin (n + 1 + 3)))) := fun i j d q => by
  simp only [CartanMatrix.D, of_apply, d, if_false, mem_filter, mem_univ, true_and] at q ⊢
  split_ifs at q <;> omega
theorem dotProduct_lam_eq (y : Fin (n + 1 + 3) → ℤ) : ∀ i, y ⬝ᵥ lam n i = ∑ k, (if InEvenRange k then y k else 0) + y ⬝ᵥ Pi.single 0 1 +
    y ⬝ᵥ Pi.single (Fin.last _) (if n % 2 = 0 then 1 - 2 * (i.1 : ℤ) else 0) := fun i => by
  simp only [dotProduct, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have := i.2
  simp only [lam, InEvenRange, Pi.single_apply, Fin.ext_iff, Fin.val_zero, Fin.val_last]
  generalize i.1 = i at *
  interval_cases i <;> split_ifs <;> first | omega | (exfalso; tauto)
theorem eq_of_lam_mod_four {k k' : Fin (n + 1 + 3)} {ε ε' : ℤ} (a : ¬ InEvenRange k) (a' : ¬ InEvenRange k') (p : ε = 1 ∨ ε = -1) (p' : ε' = 1 ∨ ε' = -1)
    (c : ∀ i, (ε * lam n i k + ε' * lam n i k') % 4 = 2) : k = k' ∧ ε = ε' := by
  have := c 0; have := c 1
  simp only [lam, InEvenRange, Fin.ext_iff, Fin.val_zero, Fin.val_one, zero_ne_one, false_and, if_false, true_and] at *
  split_ifs at this <;> omega
set_option maxHeartbeats 400000 in
theorem typeD_hasRootRealization {𝓝 : Set (IntVector (n + 1 + 3))} (h : ExpansionTermIndex (CartanMatrix.D (n + 1 + 3))) (l : 𝓝 ⊆ {y | ∃ ξ, IsHalfImage y ξ})
    (z : ∀ i, ∃ y ∈ 𝓝, y ≠ 0 ∧ (n ≠ 0 ∨ ∃ ξ, IsHalfImage y ξ ∧ lam n i ⬝ᵥ ξ = 0)) : HasRootRealization (CartanMatrix.D (n + 1 + 3)) 𝓝 := by
  obtain ⟨e, hSpans⟩ := cartanD_factorization (n + 1)
  have g1 := complex_rho_grade_one_blocks (n := n)
  have g2 := complex_rho_grade_two_blocks (n := n)
  have col := typeD_parity_coloring_bipartite (n := n)
  have hRowProp := fun i => g2 i ▸ chain_of_normal (g1 i) (by omega)
  rw [show CartanMatrix.D (n + 1 + 3) = _ from e] at h g1 hRowProp col ⊢
  obtain ⟨P, -, p2, -⟩ := exists_int_mul_isIntegral (O := fun _ _ => False) (fun _ _ _ a => a.elim) ⟨h.two, h.pos, .rfl⟩ 0 hSpans
  have mk : ∀ a k ε, (normProduct (n + 1) *ᵥ Pi.single k ε) a = (if min a.1 (n + 2) = k then ε else 0) +
      (if a.1 = n + 3 then 1 else -1) * if min (a.1 + 1) (n + 3) = k then ε else 0 := fun a k ε => by
    simp only [normProduct_mulVec_apply, Pi.single_apply, Fin.ext_iff]
  obtain ⟨s, s1, s2⟩ := h.exists_weightString_of_gram (o := 0) col (fun q => by simpa [q] using mk 0 0 1) fun m k ε a _ => or_iff_not_imp_left.2 fun q =>
    ⟨⟨if ε = 1 then k - 1 else k, by split_ifs <;> omega⟩, (dotProduct_single _ _ _).symm.trans ((mk _ k ε).trans (by
      simp only [Fin.ext_iff, Fin.val_zero] at q ⊢
      split_ifs <;> omega))⟩
  have l1 : ∀ i k, lam n i k = 1 ∨ lam n i k = -1 := fun i k => by unfold lam; split_ifs <;> simp
  have hAbsLamLeOne : ∀ i k, |lam n i k| ≤ 1 := fun i k => by rcases l1 i k with q | q <;> simp [q]
  have hMulVecLamEqSingle : ∀ i, normProduct (n + 1) *ᵥ lam n i = Pi.single (typeDSpinNode n i) 2 := fun i => funext fun a => by
    simp only [normProduct_mulVec_apply, lam, typeDSpinNode, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> omega
  have hVecMulDotLamEq : ∀ i v, (v ᵥ* normProduct (n + 1)) ⬝ᵥ lam n i = sumOutside (univ.erase (typeDSpinNode n i)) v * 2 := fun i v => by
    rw [← dotProduct_mulVec, hMulVecLamEqSingle, dotProduct_single, offSum_erase_eq (mem_univ _) (by simp)]
  have hDiffSingleImp : ∀ i m k ε, Pi.single 0 1 - m ᵥ* normProduct (n + 1) = Pi.single k ε → 1 - sumOutside (univ.erase (typeDSpinNode n i)) m * 2 = ε * lam n i k :=
    fun i m k ε a => by simpa [hVecMulDotLamEq, lam] using congrArg (· ⬝ᵥ lam n i) a
  have hEvenIffExistsSingle : ∀ i m, m ∈ s ∧ Even (sumOutside (univ.erase (typeDSpinNode n i)) m + 0) ↔ ∃ k, Pi.single 0 1 - m ᵥ* normProduct (n + 1) = Pi.single k (lam n i k) :=
    fun i m => ⟨fun ⟨a, b⟩ => ((s2 m).1 a).imp fun k ⟨ε, a, c⟩ => c.trans (congrArg _ (by
      have := hDiffSingleImp i m k ε c; have := l1 i k
      rw [Int.even_iff] at b
      rcases a with rfl | rfl <;> omega)), fun ⟨k, a⟩ => ⟨(s2 m).2 ⟨k, _, l1 i k, a⟩, by
      have := hDiffSingleImp i m k _ a
      rw [mul_self_eq_one_iff.2 (l1 i k)] at this
      exact ⟨0, by omega⟩⟩⟩
  have hGramEqOnEraseImp : ∀ i (u u' : IntVector (n + 1 + 3)), (∀ j ∈ univ.erase (typeDSpinNode n i), ((normProduct (n + 1) * (normProduct (n + 1))ᵀ) *ᵥ u) j = (_ *ᵥ u') j) →
      ∃ c : ℤ, u ᵥ* normProduct (n + 1) - u' ᵥ* normProduct (n + 1) = c • lam n i ∧ (u ᵥ* normProduct (n + 1) - u' ᵥ* normProduct (n + 1)) ⬝ᵥ lam n i = c * (n + 4) :=
    fun i u u' a => by
    obtain ⟨c, q⟩ := h.exists_smul_eq_of_kernel (b := lam n i ᵥ* P) (t := 4) (by simp) (fun k _ => by
      rw [← mulVec_mulVec, mulVec_transpose, p2, mulVec_smul, hMulVecLamEqSingle, ← Pi.single_smul]; rfl) (by simp) (by simp) a
    replace q := congrArg (· ᵥ* normProduct (n + 1)) q
    simp only [smul_vecMul, p2, sub_vecMul] at q
    generalize u ᵥ* normProduct (n + 1) - u' ᵥ* normProduct (n + 1) = w at q
    obtain rfl : w = (c / 2) • lam n i := funext fun k => by
      have : 4 * w k = c * (2 * lam n i k) := congrFun q k
      change _ = c / 2 * lam n i k
      rcases l1 i k with q | q <;> rw [q] at this ⊢ <;> omega
    exact ⟨_, rfl, by rw [smul_dotProduct, dotProduct, sum_congr rfl fun k _ => mul_self_eq_one_iff.2 (l1 i k)]; simp; omega⟩
  have hWtEqOnEraseImp : ∀ i, ∀ m ∈ s, ∀ m' ∈ s, (∀ j ∈ univ.erase (typeDSpinNode n i), wt (normProduct (n + 1) * (normProduct (n + 1))ᵀ) (normProduct (n + 1) *ᵥ Pi.single 0 1) m j =
      wt _ _ m' j) → m = m' := fun i m a m' a' q => by
    obtain ⟨c, c1, c2⟩ := hGramEqOnEraseImp i m m' fun j k => by
      rw [← h.sym, mulVec_transpose, mulVec_transpose]; exact sub_right_injective (q j k)
    obtain ⟨k, ε, b, d⟩ := (s2 m).1 a
    obtain ⟨k', ε', b', d'⟩ := (s2 m').1 a'
    have := hDiffSingleImp i _ _ _ d; have := hDiffSingleImp i _ _ _ d'; have := l1 i k; have := l1 i k'
    rw [sub_dotProduct, hVecMulDotLamEq, hVecMulDotLamEq] at c2
    have : -2 ≤ c * (n + 4) ∧ c * (n + 4) ≤ 2 := by rcases b with rfl | rfl <;> rcases b' with rfl | rfl <;> omega
    obtain rfl : c = 0 := by nlinarith [Nat.cast_nonneg (α := ℤ) n]
    exact h.inj (y := 0) (congrArg _ (sub_eq_zero.1 (c1.trans (zero_smul _ _))))
  have r1 : ∀ {y ξ}, IsHalfImage y ξ → ∀ v, (v ᵥ* normProduct (n + 1)) ⬝ᵥ ξ = 2 * v ⬝ᵥ y := fun a v => by
    rw [← dotProduct_mulVec, a.1, dotProduct_smul, smul_eq_mul]
  have r2 : ∀ u : Fin (n + 1 + 3) → ℤ, u ⬝ᵥ u = 2 → ∀ k, -1 ≤ u k ∧ u k ≤ 1 := fun u a k => by
    have := (single_le_sum (f := fun k => u k * u k) (fun _ _ => mul_self_nonneg _) (mem_univ k)).trans_eq a
    constructor <;> nlinarith
  have hMemEraseOfLeOne : ∀ i (k : Fin (n + 1 + 3)), k.1 ≤ 1 → k ∈ univ.erase (typeDSpinNode n i) := fun i k a => mem_erase.2 ⟨fun q => by
    have := congrArg Fin.val q
    simp only [typeDSpinNode] at this
    split_ifs at this <;> omega, mem_univ _⟩
  have hExistsEraseNeZero : ∀ i, ∀ y ∈ 𝓝, y ≠ 0 → ∃ j ∈ univ.erase (typeDSpinNode n i), y j ≠ 0 := fun i y a d => by
    obtain ⟨ξ, b, c⟩ := l a
    by_contra! q
    have p := (normProduct_mulVec_apply ξ 0).symm.trans (congrFun b 0)
    have p' := (normProduct_mulVec_apply ξ 1).symm.trans (congrFun b 1)
    rw [Pi.smul_apply, q _ (hMemEraseOfLeOne i _ (by simp))] at p p'
    rcases c with rfl | rfl | rfl | rfl
    · exact d (by simpa using b.symm)
    all_goals simp [toFamily2, Pi.single_apply, Fin.ext_iff] at p p'
  choose V v using fun k => (hSpans k (periodPoint2 k)).1
  have v1 : ∀ k u, V k ⬝ᵥ normProduct (n + 1) *ᵥ u = u k + u (periodPoint2 k) := fun k u => by simp [dotProduct_mulVec, v]
  have v2 : ∀ k u, u ⬝ᵥ (normProduct (n + 1) * (normProduct (n + 1))ᵀ) *ᵥ V k = (u ᵥ* normProduct (n + 1)) k + (u ᵥ* normProduct (n + 1)) (periodPoint2 k) := fun k u => by
    rw [h.dotProduct_mulVec_symm4, ← mulVec_mulVec, mulVec_transpose, v1]
  choose W w using fun i k => show ∃ m, Pi.single 0 1 - m ᵥ* normProduct (n + 1) = Pi.single k (lam n i k) from (l1 i k).elim
    (fun q => (hSpans 0 k).2.imp fun m a => by simp [a, q]) fun q => (hSpans 0 k).1.imp fun m a => by simp [a, q, Pi.single_neg]
  have cd : ∀ i, #(univ : Finset (Fin (n + 1 + 3))) = #{m ∈ s | Even (sumOutside (univ.erase (typeDSpinNode n i)) m + 0)} := fun i =>
    card_bij (fun k _ => W i k) (fun k _ => mem_filter.2 ((hEvenIffExistsSingle i _).2 ⟨k, w i k⟩)) (fun k _ k' _ q => by_contra fun d => by
      have := congrFun ((w i k).symm.trans (q ▸ w i k')) k
      rcases l1 i k with q | q <;> simp [d, q] at this) fun m a => ((hEvenIffExistsSingle i m).1 (mem_filter.1 a)).imp fun k b =>
        ⟨mem_univ _, h.inj ((w i k).trans b.symm)⟩
  refine ⟨_, s, _, fun i => univ.erase (typeDSpinNode n i), (univ.filter InEvenRange).image V, fun _ => 0, s1, ⟨fun i => ⟨subset_univ _, hRowProp i⟩,
    forall_mem_image.2 fun k a => ?_, fun i u _ _ a _ b => ⟨a.1, fun j q => ?_⟩, fun u _ _ a _ b => ?_, fun i => (z i).imp fun y a =>
    ⟨a.1, hExistsEraseNeZero i y a.1 a.2.1, fun u u' b b' q => ?_⟩⟩, fun y a => ?_, (cd 0).symm.trans (cd 1), ⟨0, 1, one_pos, fun i => ⟨hMemEraseOfLeOne i 0 zero_le_one,
      card_eq_one.2 ⟨0, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨s1.z.1, by simp [sumOutside], by
      simpa [wt] using mk 0 0 1⟩, fun m a => ?_⟩⟩⟩⟩, .inr fun m a m' a' b c => ?_, fun i => ⟨_, typeDEmbed n i, ∅, (by
      rw [g2]; exact h.triv (hRowProp i) ((z i).imp fun y a => ⟨a.1, hExistsEraseNeZero i y a.1 a.2.1⟩)), ⟨g1 i, by omega, fun a => g2 i ▸ mem_image_of_mem _ (mem_univ a)⟩,
      ⟨0, s1.z.1, by simp [sumOutside], fun a => ?_⟩, fun m a m' a' q => hWtEqOnEraseImp i m a m' a' q ▸ ⟨_, rfl⟩, fun _ _ m a m' a' _ _ b b' =>
      hWtEqOnEraseImp i m a m' a' (g2 i ▸ forall_mem_image.2 fun k _ => (b k).trans (b' k).symm) ▸ rfl⟩⟩
  · replace a := (mem_filter.1 a).2
    have d := (reflectIndex_involutive k).2.2 a
    refine ⟨isRoot_of_norm_two (by simp [v2, v, d, d.symm]), fun y b => ?_, fun i => ⟨0, ?_⟩, forall_mem_image.2 fun k' _ q => ?_⟩
    · obtain ⟨ξ, b, c⟩ := l b
      have := v1 k ξ
      rw [b, dotProduct_smul, smul_eq_mul] at this
      rcases c with rfl | rfl | rfl | rfl <;> simp only [toFamily2, periodPoint2, InEvenRange, Pi.zero_apply, Pi.single_apply, Fin.ext_iff, Fin.val_zero] at this a <;>
        (try split_ifs at this) <;> omega
    · have := hVecMulDotLamEq i (V k)
      simp only [v, add_dotProduct, single_dotProduct, lam, periodPoint2, InEvenRange] at this a
      split_ifs at this <;> omega
    have hkPrimeNeK : k' ≠ k := fun o => q (o ▸ rfl)
    have hkPrimeNeImgK : k' ≠ periodPoint2 k := fun o => q (h.inj (y := 0) (by rw [v, v, o, (reflectIndex_involutive k).1, add_comm (Pi.single k 1)]))
    have hImgKPrimeNeK : periodPoint2 k' ≠ k := fun o => hkPrimeNeImgK (by rw [← o, (reflectIndex_involutive k').1])
    have hImgKPrimeNeImgK : periodPoint2 k' ≠ periodPoint2 k := fun o => hkPrimeNeK (by rw [← (reflectIndex_involutive k).1, ← o, (reflectIndex_involutive k').1])
    simp [v2, v, hkPrimeNeK, hkPrimeNeImgK, hImgKPrimeNeK, hImgKPrimeNeImgK]
  · have := abs_le.1 ((abs_dot_le_self_dot (hAbsLamLeOne i)).trans_eq ((dotProduct_mul_transpose_self u).symm.trans a.1))
    rw [hVecMulDotLamEq, Int.even_iff, offSum_erase_eq (mem_univ _) a.2] at *
    rw [show j = typeDSpinNode n i by simpa using q]
    omega
  · have p := r2 _ ((dotProduct_mul_transpose_self u).symm.trans a.1)
    have q := fun i => hVecMulDotLamEq i u
    replace b := fun k m => (v2 k u).symm.trans (b _ (mem_image_of_mem V (mem_filter.2 ⟨mem_univ k, m⟩)))
    generalize u ᵥ* normProduct (n + 1) = y at p q b
    have t : ∑ k, (if InEvenRange k then y k else 0) + ∑ k, (if InEvenRange k then y k else 0) = 0 := by
      nth_rw 1 [← Equiv.sum_comp (Function.Involutive.toPerm periodPoint2 fun k => (reflectIndex_involutive k).1), ← sum_add_distrib]
      exact sum_eq_zero fun k _ => by
        change ite (InEvenRange (periodPoint2 k)) (y (periodPoint2 k)) 0 + _ = 0
        have := (reflectIndex_involutive k).2.1; have := b k
        split_ifs <;> omega
    have := dotProduct_lam_eq y 0; have := dotProduct_lam_eq y 1; have := p 0; have := p (Fin.last _)
    simp only [q, dotProduct_single, Fin.exists_fin_two, Int.even_iff, Fin.val_zero, Fin.val_one] at *
    split_ifs at * <;> omega
  · obtain ⟨c, c1, c2⟩ := hGramEqOnEraseImp i u u' q
    obtain ⟨ξ, p, d⟩ : ∃ ξ, IsHalfImage y ξ ∧ c * lam n i ⬝ᵥ ξ = 0 := a.2.2.elim (fun d => (l a.1).imp fun ξ p => ⟨p, by
      have f : ∀ u, u = 0 ∨ firstRadius (normProduct (n + 1) * (normProduct (n + 1))ᵀ) univ u → |(u ᵥ* normProduct (n + 1)) ⬝ᵥ lam n i| ≤ 2 := fun u b =>
        b.elim (fun o => by simp [o]) fun b => (abs_dot_le_self_dot (hAbsLamLeOne i)).trans_eq ((dotProduct_mul_transpose_self u).symm.trans b.1)
      have := abs_le.1 (f u b); have := abs_le.1 (f u' b')
      have : (1 : ℤ) ≤ n := by omega
      rw [sub_dotProduct] at c2
      rw [show c = 0 by nlinarith, zero_mul]⟩) (Exists.imp fun ξ p => ⟨p.1, by rw [p.2, mul_zero]⟩)
    rw [← smul_eq_mul, ← smul_dotProduct, ← c1, sub_dotProduct, r1 p, r1 p] at d
    omega
  · obtain ⟨ξ, p⟩ := l a
    refine ⟨fun u b => ?_, min (ξ 0) 0, fun i m b c => ?_⟩
    · have q := r1 p u
      have b := (dotProduct_mul_transpose_self u).symm.trans b.1
      have := r2 _ b 0
      have f : ∀ s : ℤ, |s| ≤ 1 → _ := fun s d => abs_le.1 ((abs_dot_le_self_dot (ξ := toFamily2 n s) fun k => by unfold toFamily2; split_ifs <;> simp [d]).trans_eq b)
      have := f 1 (by simp); have := f (-1) (by simp)
      rcases p.2 with rfl | rfl | rfl | rfl <;> simp only [dotProduct_zero, dotProduct_single, abs_le] at * <;> omega
    obtain ⟨k, q⟩ := (hEvenIffExistsSingle i m).1 ⟨b, c⟩
    have := congrArg (· ⬝ᵥ ξ) q
    simp only [sub_dotProduct, single_dotProduct, r1 p] at this
    rcases p.2 with rfl | rfl | rfl | rfl <;> simp only [toFamily2, lam, Pi.zero_apply, Pi.single_apply, Fin.ext_iff, Fin.val_zero, if_true] at this ⊢ <;>
      split_ifs at this <;> omega
  · obtain ⟨a, b, c⟩ := mem_filter.1 a
    obtain ⟨k, q⟩ := (hEvenIffExistsSingle i m).1 ⟨a, b⟩
    rw [weightShift_gram_eq, q, mk] at c
    obtain rfl : k = 0 := Fin.ext (by
      simp only [lam, Fin.val_zero, Nat.zero_min, show ¬ 0 = n + 3 by omega, show min (0 + 1) (n + 3) = 1 by omega, if_false] at c ⊢
      split_ifs at c <;> omega)
    exact h.inj (q.trans (by simp [lam]))
  · obtain ⟨k, ε, p, q⟩ := (s2 m).1 a
    obtain ⟨k', ε', p', q'⟩ := (s2 m').1 a'
    simp only [weightShift_gram_eq, q, q', forall_mem_image, v1, mem_filter, mem_univ, true_and] at b
    obtain ⟨rfl, rfl⟩ := eq_of_lam_mod_four (k := k) (k' := k') (fun o => by rcases p with rfl | rfl <;> simpa [(reflectIndex_involutive k).2.2 o] using (b o).1)
      (fun o => by rcases p' with rfl | rfl <;> simpa [(reflectIndex_involutive k').2.2 o] using (b o).2) p p' fun i => by
        have := hDiffSingleImp i _ _ _ q; have := hDiffSingleImp i _ _ _ q'; have := Int.even_iff.1 (c i)
        omega
    exact h.inj (q.trans q'.symm)
  simp only [wt, zero_vecMul, sub_zero, mk, typeDEmbed, Fin.ext_iff, Fin.val_zero, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> first | omega | contradiction
theorem typeD_minuscule_reduction {𝓜 : Set (IntVector (n + 1 + 3))} (h : ExpansionTermIndex (CartanMatrix.D (n + 1 + 3))) (m : ∀ μ ∈ 𝓜, MultiIndex2 (CartanMatrix.D (n + 1 + 3)) μ)
    (z : ∃ x ∈ 𝓜, x ≠ 0) : HasRealizationUpToPerm (CartanMatrix.D (n + 1 + 3)) 𝓜 := by
  rcases eq_or_ne n 0 with rfl | d
  swap
  · exact of_forall_representatives _ (fun x _ => exists_decoded_representative h x) fun 𝓝 l c => typeD_hasRootRealization h l fun _ => (h.exists_nonzero_witness m z c).imp fun _ a => ⟨a.1, a.2, .inl d⟩
  have a : ∀ 𝓜 : Set (IntVector 4), (∀ i : Fin 2, ∃ x ∈ 𝓜, (x 0 + x 2) % 2 = i ∧ (x 0 + x 3) % 2 = 1 - i) → HasRealizationUpToPerm (CartanMatrix.D 4) 𝓜 :=
    fun 𝓜 k => of_forall_representatives _ (fun x _ => exists_decoded_representative h x) fun 𝓝 l c => typeD_hasRootRealization h l fun i => by
      obtain ⟨x, a, b⟩ := k i
      obtain ⟨y, p, q⟩ := c x a
      obtain ⟨ξ, u, v⟩ := l p
      have q := d4_rootLattice_congr_iff.1 q
      have f := fun j => (normProduct_mulVec_apply ξ j).symm.trans (congrFun u j)
      have hfZero := f 0; have f2 := f 2; have hfThree := f 3
      refine ⟨y, p, fun o => by simp [o] at q; omega, .inr ⟨ξ, ⟨u, v⟩, ?_⟩⟩
      fin_cases i <;> rcases v with rfl | rfl | rfl | rfl <;> first | decide | (simp [toFamily2] at hfZero f2 hfThree b; omega)
  have t : ∀ e : Fin 4 ≃ Fin 4, (CartanMatrix.D 4).submatrix e e = CartanMatrix.D 4 → ∀ i j k, e 0 = i ∧ e 2 = j ∧ e 3 = k →
      ¬ HasRealizationUpToPerm (CartanMatrix.D 4) 𝓜 → (∃ x ∈ 𝓜, (x i + x j) % 2 ≠ 0) ∧ ∀ x ∈ 𝓜, ∀ y ∈ 𝓜,
        ¬ (((x i + x j) % 2 = 0 ∧ (x i + x k) % 2 = 1) ∧ (y i + y j) % 2 = 1 ∧ (y i + y k) % 2 = 0) := by
    rintro e q _ _ _ ⟨rfl, rfl, rfl⟩ c
    exact ⟨by_contra fun o => c (of_submatrix_reindex e (q.symm ▸ d4_minuscule_reduction_even h (Set.forall_mem_image.2 fun x a => q ▸ (m x a).withTensor e)
      (let ⟨x, a, d⟩ := z; ⟨_, ⟨x, a, rfl⟩, fun o => d (funext fun i => by simpa using congrFun o (e.symm i))⟩)
      (Set.forall_mem_image.2 fun x a => by_contra fun d => o ⟨x, a, d⟩))), fun x p y p' o => c (of_submatrix_reindex e (q.symm ▸ a _
      (Fin.forall_fin_two.2 ⟨⟨_, ⟨x, p, rfl⟩, o.1⟩, _, ⟨y, p', rfl⟩, o.2⟩)))⟩
  by_contra c
  obtain ⟨⟨x, x1, hxRight⟩, p⟩ := t (.refl _) rfl 0 2 3 (by decide) c
  obtain ⟨⟨y, hyLeft, y2⟩, q⟩ := t (.swap 0 3) (by decide) 3 2 0 (by decide) c
  obtain ⟨⟨w, hwLeft, hwRight⟩, -⟩ := t (.swap 2 3) (by decide) 0 3 2 (by decide) c
  obtain ⟨-, u⟩ := t (.swap 0 2) (by decide) 2 0 3 (by decide) c
  have := p w hwLeft x x1; have := q w hwLeft x x1; have := q x x1 y hyLeft; have := u y hyLeft x x1
  omega

end PureShimura2.LieFrameReduction.T
