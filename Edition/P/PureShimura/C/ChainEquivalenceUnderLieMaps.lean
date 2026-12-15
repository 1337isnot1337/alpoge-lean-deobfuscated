/- Reading edition
Shows that the cube condition and the elementary chain relation transfer along
intertwining Lie maps, that chains stay inside invariant subspaces, and that
ad-eigenvalues of cube elements lie in {0, 1, −1}.
-/

import P.PureShimura.U.UnipotentTwistVanishingProof
import P.PureShimura.C.CartanGeneratorsAndSimplicity
import P.PureShimura.W.WeightRelocationAndAffineLift
import P.PureShimura.I.IntegralSubalgebraEmbedding

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura2.HasPairedFlagTransfer.K
open Matrix Polynomial PureShimura2.L
open Lie (monoElt isAutomorphismMatrix)
open NormedSpace (exp)
open Lie Top Top.U
variable {D G H : Datum2}

theorem cube_of_left_inverse_intertwine {α : Matrix (Fin G.n) (Fin D.n) ℂ} {β : Matrix (Fin D.n) (Fin G.n) ℂ} (e : β * α = 1) {x y}
    (h : ad G.L ℂ y * α = α * ad D.L ℂ x) (a : ValuationFieldModels G.L y) : ValuationFieldModels D.L x := by
  simpa only [← Matrix.mul_assoc, e, one_mul, ValuationFieldModels] using congrArg (β * ·) ((pow_mul_intertwine h 3).symm.trans ((congrArg (· * α) a).trans h))
theorem chainRelated_map {β : Matrix (Fin D.n) (Fin G.n) ℂ} (h : IsAdjointIntertwiner G.L D.L β) {x y} (c : HasBoundedDuplicationModel (monoElt G.L ℂ) x y) : HasBoundedDuplicationModel (monoElt D.L ℂ) (β *ᵥ x) (β *ᵥ y) :=
  hasBoundedDuplicationModel_map _ _ (fun _ _ => (mulVec_sub _ _ _).symm) (fun _ _ => (h.monoElt _ _).symm) c
theorem mem_of_chainRelated_of_invariant {K : Submodule ℂ (Vec2 D.n ℂ)} (h : ∀ x, ∀ y ∈ K, monoElt D.L ℂ x y ∈ K) {x y} (c : HasBoundedDuplicationModel (monoElt D.L ℂ) x y) (m : y ∈ K) : x ∈ K := by
  induction c with
  | refl => exact m
  | tail _ e i => exact i (e.elim (fun e => (K.sub_mem_iff_right m).1 (e ▸ h _ _ m)) fun e => (K.sub_mem_iff_left m).1 (e ▸ h _ _ m))
theorem hasBoundedDuplicationModel_sub_of_sl2Triple {x e f h : Vec2 D.n ℂ} (a : monoElt D.L ℂ x e = e) (b : monoElt D.L ℂ x f = -f) (c : monoElt D.L ℂ x h = 0) (d : monoElt D.L ℂ e f = h)
    (p : monoElt D.L ℂ h e = 2 • e) (q : monoElt D.L ℂ h f = -(2 • f)) : HasBoundedDuplicationModel (monoElt D.L ℂ) x (x - h) := by
  refine ((Relation.ReflTransGen.single (b := x + e) (.inl ?_)).tail (c := x - h + f) (.inr ?_)).tail (.inl ?_) <;>
    unfold monoElt at * <;> simp only [ad_add, ad_sub, add_mulVec, sub_mulVec, mulVec_add, mulVec_sub, ad_mulVec_self, ad_mul_vec_antisymm e x, ad_mul_vec_antisymm e h,
      ad_mul_vec_antisymm f x, ad_mul_vec_antisymm f h, ad_mul_vec_antisymm h x, a, b, c, d, p, q] <;> module
theorem degree_blockSum_ge {c : ℂ} {x y : Vec2 D.n ℂ} (a : ValuationFieldModels D.L x) (z : y ≠ 0) (h : monoElt D.L ℂ x y = c • y) : c = 0 ∨ c = 1 ∨ c = -1 := by
  have := congrArg (· *ᵥ y) a
  simp only [pow_three, ← mulVec_mulVec, show ad D.L ℂ x *ᵥ y = _ from h, mulVec_smul, smul_smul] at this
  simpa only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] using
    (by linear_combination smul_left_injective ℂ z this : c * ((c - 1) * (c + 1)) = 0)

theorem wittVariables : orbitSeparationAssembly := fun hMainInput _ jet_row_reconstruction_of_inputs D E r A P n x x' a a' s => by
  obtain ⟨μ₀, u⟩ := jet_row_reconstruction_of_inputs r A P.isActiveSlot.1 n
  obtain ⟨𝔤, _, _, _, _, _, H, b, j, p, rfl, hJInj, hJBracket, hJStructure, hJRange, p1, p2⟩ := realization P D.mem
  replace hJBracket : ∀ x y, monoElt D.L ℂ (j x) (j y) = j ⁅x, y⁆ := fun x y => (hJBracket x y).symm
  have pr : ∀ x y, monoElt D.L ℂ x (p *ᵥ y) = p *ᵥ monoElt D.L ℂ x y := fun x y => by rw [monoElt, monoElt, mulVec_mulVec, mulVec_mulVec, (p1 x).2]
  have pl : ∀ x y, monoElt D.L ℂ (p *ᵥ x) y = p *ᵥ monoElt D.L ℂ x y := fun x y =>
    (ad_mul_vec_antisymm _ _).trans ((congrArg _ (pr y x)).trans (by rw [monoElt, ad_mul_vec_antisymm, mulVec_neg, neg_neg, monoElt]))
  have pp : ∀ x, p *ᵥ p *ᵥ x = p *ᵥ x := fun x => p2 _ (p1 x).1
  have hKerIff : ∀ d, (∀ i, monoElt D.L ℂ d (P.e i) = 0 ∧ monoElt D.L ℂ d (P.f i) = 0) ↔ p *ᵥ d = 0 := fun d => ⟨fun h => eq_zero_of_ad_eq_zero D.mem
    (ext_iff_mulVec.2 fun v => (pl d v).trans ((pr d v).symm.trans ((LT.A.standard_le (W := LinearMap.ker (ad D.L ℂ d).mulVecLin)
      (fun y k z l => (base_scale_input d y z).trans (by
        rw [show _ *ᵥ y = 0 from k, show ad D.L ℂ d *ᵥ z = 0 from l, ad_zero, zero_mulVec, mulVec_zero, add_zero])) h (p1 v).1).trans
          (zero_mulVec v).symm))), fun h i => by
    rw [← p2 _ (LT.A.e_mem_generated i), ← p2 _ (LT.A.f_mem_generated i), pr, pr, ← pl, ← pl, h, monoElt, monoElt, ad_zero]; simp⟩
  have he : ∀ (z : H) i, monoElt D.L ℂ (j z) (P.e i) = b.baseSupp i z • P.e i ∧ monoElt D.L ℂ (j z) (P.f i) = -b.baseSupp i z • P.f i :=
    fun z i => by
      rw [← (hJStructure i).1, ← (hJStructure i).2, hJBracket, hJBracket, neg_smul, ← map_smul, ← map_smul, b.baseSupp_apply_smul_e, b.baseSupp_apply_smul_f, map_neg,
        neg_neg]
      exact ⟨rfl, rfl⟩
  have h0 : ∀ z : H, (∀ i, b.baseSupp i z = 0) → j z = 0 := fun z h =>
    (p2 _ (hJRange.le ⟨z, rfl⟩)).symm.trans ((hKerIff _).1 fun i => by simpa [h] using he z i)
  have hNilpotentLift : ∀ a : 𝔤, ValuationFieldModels D.L (j a) → j a ≠ 0 → ∃ z : H, HasBoundedDuplicationModel (monoElt D.L ℂ) (j a) (j z) ∧ ∀ i, b.baseSupp i z = μ₀ i := fun a g a0 => by
    let := b.isCartanSubalgebra
    have jp : ∀ (e : 𝔤) (i : ℕ) y, ad D.L ℂ (j e) ^ i *ᵥ j y = j ((LieAlgebra.ad ℂ 𝔤 e ^ i) y) := fun e i => i.rec (by simp) fun i h y => by
      rw [pow_succ, pow_succ, ← mulVec_mulVec, show _ *ᵥ j y = _ from hJBracket e y, h]; rfl
    obtain ⟨w, hWidthBound, hGeodesicDist⟩ := hMainInput 𝔤 H a (Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := X ^ 3 - X) squarefree_X_pow_three_sub_X
      (LinearMap.ext fun y => hJInj (by simp [← jp, show ad D.L ℂ (j a) ^ 3 = _ from g, ← hJBracket, monoElt])))
    have c : HasBoundedDuplicationModel (monoElt D.L ℂ) (j a) (j (⟨_, hGeodesicDist⟩ : H)) := by
      dsimp only
      clear hGeodesicDist
      induction w with
      | nil => exact .refl
      | cons e w i =>
        replace i := i fun e m => hWidthBound e (.tail _ m)
        refine i.trans ((congrArg _ ?_).mp (chainRelated_exp_ad (chainRelated_preserves_cube_and_trace i g).1 (j e)))
        rw [exp_mulVec_of_pow_mulVec_eq_zero (N := Module.finrank ℂ 𝔤) (by
          rw [jp, ← aeval_X_pow (R := ℂ), ← (hWidthBound e (.head _)).charpoly_eq_X_pow_finrank, LinearMap.aeval_self_charpoly]; simp)]
        simp [jp]
    generalize (⟨_, hGeodesicDist⟩ : H) = z at c
    choose μ m using fun i => show ∃ k : ℤ, b.baseSupp i z = k from (degree_blockSum_ge (chainRelated_preserves_cube_and_trace c g).1 (P.mem i).1 (he z i).1).elim
      (⟨0, by simpa using ·⟩) (·.elim (⟨1, by simpa using ·⟩) (⟨-1, by simpa using ·⟩))
    obtain ⟨s, o, rfl⟩ := u μ (fun v r => by
      obtain ⟨y, hYNeZero, e⟩ := LT.exists_root_vector_of_isRoot b id r
      have := degree_blockSum_ge (chainRelated_preserves_cube_and_trace c g).1 ((map_ne_zero_iff j hJInj).2 hYNeZero) ((hJBracket _ _).trans ((congrArg j (e z)).trans (map_smul _ _ _)))
      rw [show ∑ k, v k * b.baseSupp (id k) z = (v ⬝ᵥ μ : ℤ) by simp [m, dotProduct]] at this
      norm_cast at this
      rcases this with e | e | e <;> simp [e]) fun e => a0 (mem_of_chainRelated_of_invariant (K := ⊥) (fun x y k => by rw [show y = 0 from k]; exact mulVec_zero _)
        c (h0 z (by simp [m, e])))
    clear u
    induction o with
    | z => exact ⟨z, c, by simpa using m⟩
    | s s i _ h =>
      obtain ⟨y, c, m⟩ := h
      refine ⟨y - b.baseSupp i y • b.h' i, c.trans ?_, fun k => by
        simp [m, b.baseSupp_apply_h', vecMul_transpose, mulVec_add, sub_sub, mul_comm]⟩
      have q := he y i
      have q0 : monoElt D.L ℂ (j y) (j (b.h i)) = 0 := (hJBracket _ _).trans ((congrArg j (congrArg Subtype.val
        (b.isLieAbelian_cartan.trivial y (b.h' i)))).trans (map_zero j))
      have hJLieEF := (hJBracket _ _).trans (congrArg j (b.sl2 i).lie_e_f)
      have hJLieHE := (hJBracket _ _).trans ((congrArg j (b.sl2 i).lie_h_e_nsmul).trans (map_nsmul _ _ _))
      have hJLieHF := (hJBracket _ _).trans ((congrArg j (b.sl2 i).lie_h_f_nsmul).trans ((map_neg _ _).trans (congrArg _ (map_nsmul _ _ _))))
      simp only [hJStructure] at hJLieEF hJLieHE hJLieHF
      change HasBoundedDuplicationModel _ _ (j (y - _ • b.h i))
      rcases degree_blockSum_ge (chainRelated_preserves_cube_and_trace c g).1 (P.mem i).1 q.1 with e | e | e <;>
        simp only [e, zero_smul, sub_zero, neg_smul, one_smul, neg_neg, map_sub, map_neg] at q ⊢
      exacts [.refl, hasBoundedDuplicationModel_sub_of_sl2Triple q.1 q.2 q0 hJLieEF hJLieHE hJLieHF, hasBoundedDuplicationModel_sub_of_sl2Triple q.2 q.1 ((mulVec_neg _ _).trans (neg_eq_zero.2 q0)) ((ad_mul_vec_antisymm _ _).trans
        (congrArg _ hJLieEF)) (by rw [monoElt, ad_neg, neg_mulVec]; exact neg_eq_iff_eq_neg.2 hJLieHF) (by
          rw [monoElt, ad_neg, neg_mulVec]; exact congrArg _ hJLieHE)]
  have one : ∀ x x', ValuationFieldModels D.L x → ValuationFieldModels D.L x' → (p *ᵥ x = 0 ↔ p *ᵥ x' = 0) → HasBoundedDuplicationModel (monoElt D.L ℂ) x (p *ᵥ x' + (x - p *ᵥ x)) := fun x x' a a' s => by
    have g : ∀ x, ValuationFieldModels D.L x → ∃ y, j y = p *ᵥ x ∧ ValuationFieldModels D.L (j y) := fun x a => (hJRange.ge (p1 x).1).imp fun y e => ⟨e, ext_iff_mulVec.2 fun v => by
      simpa only [e, pow_three, ← mulVec_mulVec, ← monoElt.eq_1, pl, pr, pp] using congrArg (p *ᵥ · *ᵥ v) a⟩
    simpa only [pp, add_sub_cancel] using hasBoundedDuplicationModel_map (B' := monoElt D.L ℂ) (p *ᵥ · + (x - p *ᵥ x)) (p *ᵥ ·) (fun _ _ => by
      rw [add_sub_add_right_eq_sub, mulVec_sub]) (fun c d => by
        have : p *ᵥ (x - p *ᵥ x) = 0 := by rw [mulVec_sub, pp, sub_self]
        rw [monoElt, ad_add, add_mulVec, mulVec_add, mulVec_add, ad_mulVec_self, ad_mul_vec_antisymm (x - _)]
        have k : ∀ c, monoElt D.L ℂ (p *ᵥ c) (x - p *ᵥ x) = 0 := fun c => by rw [pl, ← pr, this, monoElt, mulVec_zero]
        simp only [← monoElt.eq_1, k, pl c (p *ᵥ d), pr c d, pp, neg_zero, add_zero]) (show HasBoundedDuplicationModel (monoElt D.L ℂ) (p *ᵥ x) (p *ᵥ x') from by
      by_cases z : p *ᵥ x = 0
      · rw [z, s.1 z]; exact .refl
      obtain ⟨⟨y, e, c⟩, y', e', c'⟩ := g x a, g x' a'
      obtain ⟨⟨w, d, f⟩, w', d', f'⟩ := hNilpotentLift y c (e ▸ z), hNilpotentLift y' c' (e' ▸ mt s.2 z)
      exact e ▸ e' ▸ d.trans ((sub_eq_zero.1 ((map_sub j _ _).symm.trans (h0 (w' - w) (by simp [f, f']))) :) ▸ duplicationModel_symm d'))
  have hConjBracket : ∀ (σ : ℂ ≃+* ℂ) y z, monoElt D.L ℂ (σ ∘ y) (σ ∘ z) = σ ∘ monoElt D.L ℂ y z := fun σ y z => funext fun i => by
    simp [monoElt, ad, mulVec, dotProduct, Matrix.sum_apply]
  have hConjSymm : ∀ (σ : ℂ ≃+* ℂ) (y : Vec2 D.n ℂ), σ ∘ σ.symm ∘ y = y := fun σ y => funext fun _ => σ.apply_symm_apply _
  have s0 : ∀ (σ : ℂ ≃+* ℂ) (y : Vec2 D.n ℂ), σ ∘ y = 0 ↔ y = 0 := fun σ y => by simp [funext_iff]
  have hConjSub : ∀ (σ : ℂ ≃+* ℂ) (y z : Vec2 D.n ℂ), σ ∘ y - σ ∘ z = σ ∘ (y - z) := fun σ y z => funext fun _ => (map_sub σ _ _).symm
  have hConjPreserve : ∀ (σ : ℂ ≃+* ℂ) y, ValuationFieldModels D.L y → ValuationFieldModels D.L (σ ∘ y) := fun σ y a => ext_iff_mulVec.2 fun v => by
    rw [← hConjSymm σ v]
    simpa only [pow_three, ← mulVec_mulVec, ← monoElt.eq_1, hConjBracket] using congrArg (fun M => σ ∘ (M *ᵥ σ.symm ∘ v)) a
  have hConjKerIff : ∀ (σ : ℂ ≃+* ℂ) d, CommutesWithConjugatePairs D.L P.e P.f σ d ↔ p *ᵥ σ.symm ∘ d = 0 := fun σ d => by
    rw [← hKerIff, ← congrArg (CommutesWithConjugatePairs D.L P.e P.f σ) (hConjSymm σ d)]; simp only [CommutesWithConjugatePairs, hConjBracket, s0]
  obtain ⟨y, c, hMaximal⟩ := exists_maximalFor_of_wellFoundedGT (HasBoundedDuplicationModel (monoElt D.L ℂ) x) (fun y => LinearMap.ker (ad D.L ℂ (y - x')).mulVecLin)
    ⟨x, .refl⟩
  refine sub_eq_zero.1 (eq_zero_of_bracket_eq_zero P D.mem (x := y - x') fun σ i => ?_) ▸ c
  have k := hasBoundedDuplicationModel_map (σ.symm ∘ ·) _ (hConjSub _) (hConjBracket _) c
  have id : ∀ x, ∀ y ∈ LinearMap.ker p.mulVecLin, monoElt D.L ℂ x y ∈ LinearMap.ker p.mulVecLin := fun x y h =>
    (pr x y).symm.trans (by rw [show p *ᵥ y = 0 from h, monoElt, mulVec_zero])
  have c' := hasBoundedDuplicationModel_map (σ ∘ ·) _ (hConjSub _) (hConjBracket _) (one _ _ (hConjPreserve σ.symm _ (chainRelated_preserves_cube_and_trace c a).1) (hConjPreserve _ _ a') (Iff.trans ⟨mem_of_chainRelated_of_invariant id k,
    mem_of_chainRelated_of_invariant id (duplicationModel_symm k)⟩ ((hConjKerIff σ x).symm.trans ((s σ).trans (hConjKerIff σ x')))))
  have e : ∀ v, ad D.L ℂ (σ ∘ (p *ᵥ σ.symm ∘ x' + (σ.symm ∘ y - p *ᵥ σ.symm ∘ y)) - x') *ᵥ σ ∘ v =
      σ ∘ (monoElt D.L ℂ (σ.symm ∘ (y - x')) v - p *ᵥ monoElt D.L ℂ (σ.symm ∘ (y - x')) v) := fun v => by
    rw [← pl, monoElt, monoElt, ← sub_mulVec, ← ad_sub, ← monoElt.eq_1, ← monoElt.eq_1, ← hConjBracket, ← hConjSub σ.symm, mulVec_sub]
    exact congrArg (monoElt D.L ℂ · _) (funext fun i => by simp; ring)
  refine hMaximal (c.trans (hConjSymm σ y ▸ c' :)) (fun v h => ?_) ((e _).trans ((s0 _ _).2 ?_))
  · rw [← hConjSymm σ v]
    exact (e _).trans (by rw [hConjBracket, show monoElt D.L ℂ _ v = 0 from h, (s0 _ _).2 rfl, mulVec_zero, sub_zero, s0])
  rw [← pr, p2 _ (LT.A.e_mem_generated i), sub_self]

end PureShimura2.HasPairedFlagTransfer.K
