/- Reading edition
Studies matrices congruent to the identity modulo square zero ideals, writes them as one
plus an adjoint matrix, and builds successive approximations solving twisted conjugacy
equations together with norm products under a ring endomorphism.
-/

import P.PureShimura.J.JordanConjugacyOverFields
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R]
open SecondAuxIndex (WittMultiIndex IntLatticeAut AdmissibleRing IsRegularCoweight)
open IsLocalRing
variable {Λ : AuxVar2 l} {g g' θ θ' M : SquareMatrix n R} {y z : Vec2 n R} {J : Ideal R}

open Classical in
variable (H R Λ) in
def diagonalProjector (b : Fin n) : SquareMatrix n R := diagonal fun a => if H.wt a - H.wt b ∈ Λ then 1 else 0
theorem mem_iff_commute_diagonalProjector : g ∈ TaggedSlotIndex H R Λ ↔ ∀ b, g * diagonalProjector H R Λ b = diagonalProjector H R Λ b * g :=
  ⟨fun h b => Matrix.ext fun p q => by
    rw [diagonalProjector, mul_diagonal, diagonal_mul, mul_comm]
    by_cases c : H.wt p - H.wt q ∈ Λ
    · have e : H.wt p - H.wt b ∈ Λ ↔ H.wt q - H.wt b ∈ Λ := by rw [← sub_add_sub_cancel _ (H.wt q)]; exact add_mem_cancel_left c
      exact (em (H.wt q - H.wt b ∈ Λ)).elim (fun d => by rw [if_pos d, if_pos (e.2 d)]) fun d => by rw [if_neg d, if_neg (mt e.1 d)]
    · rw [h p q c, mul_zero, mul_zero],
  fun h p q (c : _ ∉ Λ) => by
    have := congrFun₂ (h q) p q
    rwa [diagonalProjector, mul_diagonal, diagonal_mul, if_neg c, if_pos (by simp), mul_one, zero_mul] at this⟩
theorem inverse_commute_of_commute {P : SquareMatrix n R} (e : g * g' = 1) (h : g * P = P * g) : g' * P = P * g' := by
  rw [← mul_one (g' * P), ← e, mul_assoc, ← mul_assoc P, ← h, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
theorem inverse_mem_graded (e : g * g' = 1) (h : g ∈ TaggedSlotIndex H R Λ) : g' ∈ TaggedSlotIndex H R Λ := mem_iff_commute_diagonalProjector.2 fun b => inverse_commute_of_commute e (mem_iff_commute_diagonalProjector.1 h b)
theorem IsGoodRing.conj_mem_graded_of_stabilizer (γ : IsGoodRing H R) (hm : harm H.L θ) (e : θ * θ' = 1) (k : θ ∈ PrimeFieldClosure2 H R Λ) (hg : g ∈ G H Λ ⊤) : θ * g * θ' ∈ TaggedSlotIndex H R Λ :=
  mem_iff_commute_diagonalProjector.2 fun b => by
    have e' := mul_eq_one_comm.1 e
    have q : ∀ y ∈ supportedOn2 H R Λ, Commute (ad H.L R y) (θ' * diagonalProjector H R Λ b * θ) := fun y a => by
      rw [Commute, SemiconjBy, mul_assoc _ θ, hm, mul_assoc θ' _ (_ * θ), ← mul_assoc (diagonalProjector H R Λ b), ← mem_iff_commute_diagonalProjector.1 (ad_mem_graded_of_support (k y a)), hm.ad_mulVec_eq_conj e]
      simp only [← mul_assoc, e', one_mul]
    have := SecondAuxIndex.G_induction (P := fun g => Commute g (θ' * diagonalProjector H R Λ b * θ)) (fun u _ => Matrix.ext fun p r => by
      obtain ⟨h, d, hd, h0, -, d2⟩ := γ.reg2
      have := congrFun₂ (q h fun a c => h0 a fun f => c (f ▸ zero_mem Λ)).eq p r
      rw [hd, mul_diagonal, diagonal_mul, mul_comm _ (d r), ← sub_eq_zero, ← sub_mul] at this
      rw [SecondAuxIndex.torusElement2, mul_diagonal, diagonal_mul, mul_comm]
      exact (em (H.wt p = H.wt r)).elim (fun c => by rw [c]) fun c => by rw [(d2 p r c).mul_right_eq_zero.1 this, zero_mul, zero_mul])
      (fun i _ c a _ => ((Commute.one_left _).add_left ((q _ (single_mem_supportedOn c)).smul_left _)).add_left (((q _ (single_mem_supportedOn c)).pow_left 2).smul_left _))
      (fun _ _ => Commute.mul_left) hg
    rw [← mul_one (_ * diagonalProjector H R Λ b), ← e, mul_assoc θ g, mul_assoc θ, mul_assoc g, mul_assoc θ, ← mul_assoc _ θ θ', mul_assoc g, this.eq]
    simp only [← mul_assoc, e, one_mul]
variable (H Λ J) in
def idealSupportedVectors : Submodule R (Vec2 n R) := supportedOn2 H R Λ ⊓ .pi Set.univ fun _ => J
theorem ad_apply_mem_ideal (h : ∀ i, y i ∈ J) (a b) : ad H.L R y a b ∈ J := by
  rw [ad, Matrix.sum_apply]; exact sum_mem fun i _ => J.mul_mem_right _ (h i)
theorem twisted_mulVec_mem_idealSupported (σ : R →+* R) (s : ∀ b ∈ J, σ b ∈ J) (k : θ ∈ PrimeFieldClosure2 H R Λ) (h : y ∈ idealSupportedVectors H Λ J) : θ *ᵥ (σ ∘ y) ∈ idealSupportedVectors H Λ J :=
  ⟨k _ (map_mem_weightSpace σ h.1), fun a _ => show ∑ b, θ a b * σ (y b) ∈ J from J.sum_mem fun b _ => J.mul_mem_left _ (s _ (h.2 b trivial))⟩
section
variable (hIndexJ : ∀ a ∈ J, ∀ b ∈ J, a * b = 0)
include hIndexJ
theorem mul_eq_zero_of_mem_sq_zero_ideal {N : SquareMatrix n R} (h : ∀ a b, M a b ∈ J) (h' : ∀ a b, N a b ∈ J) : M * N = 0 :=
  Matrix.ext fun _ _ => Matrix.mul_apply.trans (Finset.sum_eq_zero fun _ _ => hIndexJ _ (h _ _) _ (h' _ _))
theorem one_add_ad_mul_one_add_ad (h : y ∈ idealSupportedVectors H Λ J) (h' : z ∈ idealSupportedVectors H Λ J) : (1 + ad H.L R y) * (1 + ad H.L R z) = 1 + ad H.L R (y + z) := by
  rw [mul_add, mul_one, add_mul, one_mul, mul_eq_zero_of_mem_sq_zero_ideal hIndexJ (ad_apply_mem_ideal fun i => h.2 i trivial) (ad_apply_mem_ideal fun i => h'.2 i trivial), add_zero, ad_add, add_assoc]
theorem preserves_bracket_iff_derivation (h : ∀ a b, M a b ∈ J) (y) : (1 + M) * ad H.L R y = ad H.L R ((1 + M) *ᵥ y) * (1 + M) ↔
    ad H.L R (M *ᵥ y) = M * ad H.L R y - ad H.L R y * M := by
  rw [add_mulVec, one_mulVec, ad_add, add_mul, add_mul, mul_add, mul_add, one_mul, mul_one, mul_one,
    mul_eq_zero_of_mem_sq_zero_ideal hIndexJ (ad_apply_mem_ideal (y := M *ᵥ y) fun i => show ∑ b, M i b * y b ∈ J from J.sum_mem fun b _ => J.mul_mem_right _ (h i b)) h, add_zero, add_assoc, add_right_inj, eq_sub_iff_add_eq', eq_comm]
theorem IsGoodRing.exists_ad_of_congr_one (γ : IsGoodRing H R) (hg : g ∈ heightSubmodule H R Λ.toAddSubmonoid) (h : EntrywiseCongrMod J g 1) : ∃ y ∈ idealSupportedVectors H Λ J, g = 1 + ad H.L R y := by
  obtain ⟨y, e⟩ := γ.tripleUltrafilter fun i => (preserves_bracket_iff_derivation hIndexJ h _).1 (by rw [add_sub_cancel]; exact hg.1 _)
  refine ⟨y, ⟨fun _ => γ.apply_eq_zero_of_ad_mem (e ▸ sub_mem hg.2 (diagonal_mem_graded (zero_mem Λ) _)), fun i _ => Ideal.Quotient.eq_zero_iff_mem.1 (congrFun
    ((γ.map (Ideal.Quotient.mk J)).inj (y := Ideal.Quotient.mk J ∘ y) ?_) i)⟩, by rw [← e, add_sub_cancel]⟩
  rw [← ad_map_ringHom, ← e]; exact Matrix.ext fun a b => Ideal.Quotient.eq_zero_iff_mem.2 (h a b)
theorem IsGoodRing.one_add_ad_mem_group (γ : IsGoodRing H R) (δ : AdmissibleRing H R) (h : y ∈ idealSupportedVectors H Λ J) : 1 + ad H.L R y ∈ G H Λ ⊤ := by
  have := isLocalHom_of_le_jacobson_bot J fun a b => Ideal.mem_jacobson_bot.2 fun c =>
    IsUnit.of_mul_eq_one (1 - a * c) (by linear_combination (-c * c) * hIndexJ a b a b)
  have e := one_add_ad_mul_one_add_ad hIndexJ h (neg_mem h)
  rw [add_neg_cancel, ad_zero, add_zero] at e
  have s := add_mem (diagonal_mem_graded (zero_mem Λ) _ : (1 : SquareMatrix n R) ∈ TaggedSlotIndex H R Λ) (ad_mem_graded_of_support h.1)
  refine γ.lift δ _ (Ideal.Quotient.mk_surjective (I := J)) (fun v => (preserves_bracket_iff_derivation hIndexJ (ad_apply_mem_ideal fun i => h.2 i trivial) v).2 (ad_bracket_eq_commutator _ _)) e s (inverse_mem_graded e s) ?_
  rw [map_add, map_one, show (Ideal.Quotient.mk J).mapMatrix _ = 0 from Matrix.ext fun a b =>
    Ideal.Quotient.eq_zero_iff_mem.2 (ad_apply_mem_ideal (fun i => h.2 i trivial) a b), add_zero]
  exact one_mem _
end
theorem congrMod_iff_quotient_map_eq : EntrywiseCongrMod J g g' ↔ (Ideal.Quotient.mk J).mapMatrix g = (Ideal.Quotient.mk J).mapMatrix g' :=
  ⟨fun h => Matrix.ext fun a b => Ideal.Quotient.eq.2 (h a b), fun h a b => Ideal.Quotient.eq.1 (congrFun₂ h a b)⟩
variable (γ : IsGoodRing H R) (δ : AdmissibleRing H R) (I : Ideal R) [IsAdicComplete I R]
include γ δ
theorem IsGoodRing.ultralimitFiltration {p : ℕ → SquareMatrix n R → Prop} (st : ∀ j, ∀ h ∈ G H Λ ⊤, p j h → ∃ h' ∈ G H Λ ⊤, p (j + 1) h' ∧ EntrywiseCongrMod (I ^ (j + 1)) h h')
    (hg : g ∈ G H Λ ⊤) (h0 : p 0 g) : ∃ h ∈ G H Λ ⊤, EntrywiseCongrMod I g h ∧ ∀ j, ∃ h', p j h' ∧ EntrywiseCongrMod (I ^ j) h' h := by
  choose! s s1 s2 mulVec_eq_zero_of_det_ne_zero using st
  let f : ℕ → SquareMatrix n R := fun j => j.rec g s
  have f1 : ∀ j, f j ∈ G H Λ ⊤ ∧ p j (f j) := fun j => j.rec ⟨hg, h0⟩ fun j a => ⟨s1 j _ a.1 a.2, s2 j _ a.1 a.2⟩
  have f2 := fun j => mulVec_eq_zero_of_det_ne_zero j _ (f1 j).1 (f1 j).2
  choose h hh using fun a b => IsPrecomplete.prec' (I := I) (fun j => f j a b) ((AdicCompletion.isAdicCauchy_iff I R _).2 fun j =>
    SModEq.sub_mem.2 (by rw [smul_eq_mul, Ideal.mul_top]; exact Ideal.pow_le_pow_right j.le_succ (f2 j a b)))
  have hModEq : ∀ j, EntrywiseCongrMod (I ^ j) (f j) (of h) := fun j a b => by simpa [SModEq.sub_mem] using hh a b j
  have hMemG : ∀ j, (Ideal.Quotient.mk (I ^ j)).mapMatrix (of h) ∈ G H Λ ⊤ := fun j => congrMod_iff_quotient_map_eq.1 (hModEq j) ▸ map_mem_group _ γ.two (f1 j).1
  have z : ∀ a : R, (∀ j, Ideal.Quotient.mk (I ^ j) a = 0) → a = 0 := fun a e => IsHausdorff.haus' (I := I) a fun j =>
    SModEq.zero.2 (by rw [smul_eq_mul, Ideal.mul_top]; exact Ideal.Quotient.eq_zero_iff_mem.1 (e j))
  have := isLocalHom_of_le_jacobson_bot (I ^ 1) ((pow_one I).trans_le (IsAdicComplete.le_jacobson_bot I))
  obtain ⟨h', e⟩ := ((isUnit_iff_isUnit_det _).2 (isUnit_of_map_unit (Ideal.Quotient.mk (I ^ 1)) (of h).det (by
    rw [RingHom.map_det]; exact (isUnit_iff_isUnit_det _).1 ((γ.map (Ideal.Quotient.mk _)).mem_lieAut_of_mem_G (hMemG 1)).1))).exists_right_inv
  have sh : of h ∈ TaggedSlotIndex H R Λ := fun a b c => z _ fun j => ((γ.map (Ideal.Quotient.mk _)).G_le_heightSubmodule (hMemG j)).2 a b c
  refine ⟨of h, γ.lift δ _ Ideal.Quotient.mk_surjective (homogeneous_trans fun i => sub_eq_zero.1 (Matrix.ext fun a b => z _ fun j => congrFun₂
    ((map_ad_intertwiner_defect (Ideal.Quotient.mk (I ^ j)) _ i).trans (sub_eq_zero.2 (((γ.map (Ideal.Quotient.mk _)).G_le_heightSubmodule (hMemG j)).1 _))) a b)) e sh (inverse_mem_graded e sh) (hMemG 1),
    pow_one I ▸ congrMod_iff_quotient_map_eq.2 ((congrMod_iff_quotient_map_eq.1 (f2 0)).trans (congrMod_iff_quotient_map_eq.1 (hModEq 1))), fun j => ⟨_, (f1 j).2, hModEq j⟩⟩
theorem IsGoodRing.exists_twisted_conj (σ : R →+* R) (hσ : ∀ a ∈ I, σ a ∈ I) (hm : harm H.L θ) (e : θ * θ' = 1) (k : θ ∈ PrimeFieldClosure2 H R Λ) (hg : g * θ' ∈ G H Λ ⊤)
    (presentedSubmodule : ∀ (A : Type) [CommRing A] [Algebra R A] (J : Ideal A) (τ : A →+* A), Function.Surjective (algebraMap R A) →
      τ.comp (algebraMap R A) = (algebraMap R A).comp σ → (∀ a ∈ I, ∀ b ∈ J, a • b = 0) → (∀ a ∈ J, ∀ b ∈ J, a * b = 0) → (∀ b ∈ J, τ b ∈ J) →
      ∀ y ∈ idealSupportedVectors H Λ J, ∀ h h' : SquareMatrix n A, h * h' = 1 → h * (algebraMap R A).mapMatrix g * τ.mapMatrix h' = (1 + ad H.L A y) * (algebraMap R A).mapMatrix θ →
        ∃ z ∈ idealSupportedVectors H Λ J, z + y = (algebraMap R A).mapMatrix θ *ᵥ (τ ∘ z))
    {h₀} (h0 : h₀ ∈ G H Λ ⊤) (h1 : EntrywiseCongrMod I (h₀ * g) (θ * σ.mapMatrix h₀)) : ∃ h ∈ G H Λ ⊤, EntrywiseCongrMod I h₀ h ∧ h * g = θ * σ.mapMatrix h := by
  have e' := mul_eq_one_comm.1 e
  have sp : ∀ j, I ^ j ≤ (I ^ j).comap σ := fun j => (Ideal.pow_right_mono (show I ≤ I.comap σ from hσ) j).trans (Ideal.le_comap_pow σ j)
  obtain ⟨h, a, b, c⟩ := γ.ultralimitFiltration δ I (p := fun j h => EntrywiseCongrMod (I ^ (j + 1)) (h * g) (θ * σ.mapMatrix h)) (fun j h a b => by
    let π := Ideal.Quotient.mk (I ^ (j + 2))
    have sj : Function.Surjective π := Ideal.Quotient.mk_surjective
    let τ := Ideal.quotientMap _ σ (sp (j + 2))
    have t : τ.comp π = π.comp σ := Ideal.quotientMap_comp_mk _
    have m : ∀ a, π a ∈ (I ^ (j + 1)).map π ↔ a ∈ I ^ (j + 1) := fun a => Ideal.mem_quotient_iff_mem (Ideal.pow_le_pow_right (by omega))
    have z : ∀ a ∈ I, ∀ b ∈ (I ^ (j + 1)).map π, π a * b = 0 := fun a p => sj.forall.2 fun b q =>
      Ideal.Quotient.eq_zero_iff_mem.2 (pow_succ' I (j + 1) ▸ Ideal.mul_mem_mul p ((m b).1 q))
    have z' : ∀ a ∈ (I ^ (j + 1)).map π, ∀ b ∈ (I ^ (j + 1)).map π, a * b = 0 := sj.forall.2 fun a p => z a (Ideal.pow_le_self (by omega) ((m a).1 p))
    obtain ⟨h', a1, a2, a3⟩ := γ.G_le_units a
    have hAMap2 := map_mem_group σ γ.two a1
    obtain ⟨y, theta_mem_projective_cone, y2⟩ := (γ.map π).exists_ad_of_congr_one z' (g := π.mapMatrix (h * (g * θ') * (θ * σ.mapMatrix h' * θ'))) (Λ := Λ)
      ⟨homRep_map π ((γ.G_le_heightSubmodule (mul_mem a hg)).1.mul ((hm.mul (γ.G_le_heightSubmodule hAMap2).1).mul (hm.inv2 e))),
        mapMatrix_mem_taggedSlotIndex π (mul_mem_graded_of_add_mem (γ.G_le_heightSubmodule (mul_mem a hg)).2 (γ.conj_mem_graded_of_stabilizer hm e k hAMap2) (SecondAuxIndex.lattice_add_mem2 Λ))⟩ fun p q => by
      rw [← map_one π.mapMatrix, ← map_sub]
      refine (m _).2 (congrMod_iff_quotient_map_eq.2 ?_ p q)
      rw [← mul_assoc h, mul_assoc, mul_assoc θ, ← mul_assoc θ', e', one_mul, map_mul, congrMod_iff_quotient_map_eq.1 b, ← map_mul,
        SecondAuxIndex.mul_inv_pair e (by rw [← map_mul, a2, map_one])]
    replace y2 : π.mapMatrix h * π.mapMatrix g * τ.mapMatrix (π.mapMatrix h') = (1 + ad H.L _ y) * π.mapMatrix θ := by
      rw [← y2, mul_supported, t, ← mul_supported, ← map_mul, ← map_mul, ← map_mul]
      simp only [mul_assoc, ← mul_assoc θ' θ, e', one_mul, mul_one]
    obtain ⟨v, v1, v2⟩ := presentedSubmodule _ _ τ sj t z z' (sj.forall.2 fun b q => (m _).2 (sp _ ((m b).1 q))) y theta_mem_projective_cone _ _ (by rw [← map_mul, a2, map_one]) y2
    have := isLocalHom_of_le_jacobson_bot (I ^ (j + 2)) ((Ideal.pow_le_self (by omega)).trans (IsAdicComplete.le_jacobson_bot I))
    obtain ⟨r, r1, r2⟩ := group_le_map π γ.two sj ((γ.map π).one_add_ad_mem_group z' (δ.map π) v1)
    refine ⟨_, mul_mem r1 a, congrMod_iff_quotient_map_eq.2 (show π.mapMatrix _ = π.mapMatrix _ from ?_), congrMod_iff_quotient_map_eq.2 ?_⟩
    · rw [map_mul _ θ, mul_supported, ← t, ← mul_supported, ← mul_one (π.mapMatrix (r * h * g)), ← map_one (τ.comp π).mapMatrix, ← a3, ← mul_supported]
      simp only [map_mul, r2, ← mul_assoc]
      rw [mul_assoc (1 + _), mul_assoc (1 + _), y2, ← mul_assoc, one_add_ad_mul_one_add_ad z' v1 theta_mem_projective_cone, v2, map_add, map_one, ad_map_ringHom, mul_add, add_mul, homRep_map π hm,
        one_mul, mul_one]
      rfl
    · rw [map_mul, congrMod_iff_quotient_map_eq.1 (show EntrywiseCongrMod _ r 1 from fun p q => (m _).1 ?_), map_one, one_mul]
      exact Set.mem_of_eq_of_mem (congrFun₂ (show π.mapMatrix (r - 1) = _ by rw [map_sub, r2, map_one, add_sub_cancel_left]) p q)
        (ad_apply_mem_ideal (fun i => v1.2 i trivial) p q)) h0 ((pow_one I).symm ▸ h1)
  refine ⟨h, a, b, sub_eq_zero.1 (Matrix.ext fun p q => IsHausdorff.haus' (I := I) _ fun j => SModEq.zero.2 ?_)⟩
  obtain ⟨h', c1, c2⟩ := c j
  rw [smul_eq_mul, Ideal.mul_top]
  refine congrMod_iff_quotient_map_eq.2 ?_ p q
  rw [map_mul, map_mul, ← congrMod_iff_quotient_map_eq.1 c2, ← congrMod_iff_quotient_map_eq.1 (show EntrywiseCongrMod _ (σ.mapMatrix h') (σ.mapMatrix h) from fun p q => Set.mem_of_eq_of_mem (map_sub σ _ _).symm (Ideal.mem_comap.1 (sp j (c2 p q)))),
    ← map_mul, ← map_mul]
  exact congrMod_iff_quotient_map_eq.1 fun p q => Ideal.pow_le_pow_right j.le_succ (c1 p q)
omit γ δ

def digitIndex (τ : R →+* R) (g : SquareMatrix n R) : ℕ → SquareMatrix n R
  | 0 => 1
  | m + 1 => g * τ.mapMatrix (digitIndex τ g m)
theorem digitIndex_eq_prod_map (τ : R →+* R) (g : SquareMatrix n R) (m) : digitIndex τ g m = ((List.range m).map fun j => g.map (τ ^ j : R →+* R)).prod := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [digitIndex, ih, map_list_prod, List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map, List.map_map]
    exact congrArg (fun f => g * ((List.range m).map f).prod) (funext fun j => by simp only [Function.comp, Nat.succ_eq_add_one, pow_succ']; rfl)
theorem map_twistedNorm {A : Type} [CommRing A] {φ : R →+* A} {σ τ} (e : RingHom.comp τ φ = φ.comp σ) (g : SquareMatrix n R) (m) :
    φ.mapMatrix (digitIndex σ g m) = digitIndex τ (φ.mapMatrix g) m := by
  induction m with
  | zero => exact map_one _
  | succ m ih => rw [digitIndex, digitIndex, map_mul, mul_supported, ← e, ← mul_supported, ih]
theorem twistedNorm_conj (τ : R →+* R) (e : θ * θ' = 1) (m) : digitIndex τ (θ * g * τ.mapMatrix θ') m = θ * digitIndex τ g m * (τ ^ m).mapMatrix θ' := by
  induction m with
  | zero => exact (((congrArg₂ _ (mul_one θ) rfl)).trans e).symm
  | succ m ih =>
    rw [digitIndex, digitIndex, ih, mul_assoc _ (τ.mapMatrix θ'), ← map_mul, ← mul_assoc θ', ← mul_assoc θ', mul_eq_one_comm.1 e, one_mul, map_mul, pow_succ', ← mul_assoc,
      mul_assoc θ]
    rfl
theorem statement_of_gramBounds (reg : GramDeterminantAndGenerationBounds) : KummerInertiaRootGeneration := fun n l H σ => by
  obtain ⟨c1, c0, h1⟩ := exists_good_field_bound reg σ
  obtain ⟨c2, -, h2⟩ := σ.std_properties
  refine ⟨c1 + c2, by omega, fun Λ O _ _ _ _ τ e ζ ok hOkAux pr hTraceBound t1 t2 g hg hn => ?_⟩
  obtain ⟨γ, δ⟩ := h2 _ le_add_self O ok.unit'
  obtain ⟨γ', δ', hGammaDelta⟩ := h1 _ le_self_add _ (map_natCast (residue O) _ ▸ ok.unit'.map (residue O))
  have hResidueComp : (RingHom.id _).comp (residue O) = (residue O).comp τ := RingHom.ext fun a => (Ideal.Quotient.eq.2 (t2 a)).symm
  have e0 : (e : ResidueField O) ≠ 0 := (map_natCast (residue O) _ ▸ hOkAux.map (residue O)).ne_zero
  have : NeZero e := ⟨fun f => e0 (by simp [f])⟩
  rw [← digitIndex_eq_prod_map] at hn
  obtain ⟨h, a1, _, a2, u, a3, hAMap2, hIterAckFive⟩ := γ'.exists_jordan_conj δ' (hGammaDelta Λ) (map_mem_group _ γ.two hg)
  obtain ⟨z, -, rfl⟩ := SecondAuxIndex.mem_torus_iff.1 a2
  obtain ⟨-, hScaledLe, hTagCapacity⟩ := γ'.eq_one_of_lower_torus_upper (one_mem _) (pow_mem a2 e) (pow_mem a3 e) (by
    have q : ∀ m, digitIndex (RingHom.id _) ((residue O).mapMatrix g) m = (residue O).mapMatrix g ^ m := fun m =>
      m.rec rfl fun m ih => by rw [digitIndex, ih, pow_succ']; rfl
    rw [one_mul, ← Commute.mul_pow hIterAckFive, ← (γ'.mem_lieAut_of_mem_G a1).1.mul_left_inj, ← (SemiconjBy.pow_right hAMap2 e).eq, ← q, ← map_twistedNorm hResidueComp, hn, map_one, mul_one, one_mul])
  obtain rfl : u = 1 := sub_eq_zero.1 (eq_zero_of_mem_all_levels (H := H) (S := Λ) (ν := 1) fun j => j.rec (γ'.mem_upper_iff.1 a3).2 fun j ih => by
    have := mem_affineLineGrading_of_le (mul_mem_affineLineGrading (SecondAuxIndex.lattice_add_mem2 Λ) (sum_mem fun i (_ : i ∈ Finset.range e) => (γ'.mem_upper_iff.1 (pow_mem a3 i)).2) ih) (show j + 1 ≤ _ by omega)
    rwa [Finset.sum_sub_distrib, sub_mul, geom_sum_mul, hTagCapacity, sub_self, zero_sub, neg_mem_iff, Finset.sum_const, Finset.card_range, smul_mul_assoc,
      one_mul, ← Nat.cast_smul_eq_nsmul (ResidueField O), Submodule.smul_mem_iff _ e0] at this)
  choose ν _ hν using fun j => pr.eq_pow_of_pow_eq_one (ξ := (z j).1) (by
    obtain ⟨b, f⟩ := σ.base.1 j
    simpa [SecondAuxIndex.torusElement2, diagonal_pow, f, SecondAuxIndex.unitPow_single] using congrFun₂ hScaledLe b b)
  replace a1 := group_le_map _ γ.two residue_surjective a1
  obtain ⟨h, a1, rfl⟩ := a1
  have hZetaFixed : Units.map τ ζ = ζ := Units.ext (Units.mul_inv_eq_one.1 (sub_eq_zero.1 ((isUnit_of_map_unit (residue O) _ (by
      have : residue O (τ ζ * ζ⁻¹.1) = 1 := by rw [map_mul, ← RingHom.comp_apply _ τ, ← hResidueComp, RingHom.id_comp, ← map_mul, ζ.mul_inv, map_one]
      simpa only [map_sum, map_pow, this, one_geom_sum] using e0.isUnit)).mul_right_eq_zero.1 ((geom_sum_mul (τ ζ * ζ⁻¹.1) e).trans (by
        rw [mul_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow, hTraceBound]; simp)))))
  obtain ⟨d, d1, d2, d3, hDPow⟩ : ∃ d, d = H.scale2 (fun j => ν j) ζ ∧ d ∈ G H Λ ⊤ ∧ τ.mapMatrix d = d ∧ d ^ e = 1 :=
    ⟨_, rfl, T_le_G (SecondAuxIndex.torusElt_mem_torus2 _ _), by rw [mapMatrix_tensorPow, hZetaFixed], by rw [tensorPow_pow, hTraceBound, tensorPow_one]⟩
  obtain ⟨d', hCombinedCost, hDerivSixZero, -⟩ := γ.G_le_units d2
  obtain ⟨k, hAdjointPairs, -, hKAddTwo⟩ := γ.exists_twisted_conj δ (maximalIdeal O) τ (fun a b => by simpa using add_mem (t2 a) b) (γ.G_le_heightSubmodule d2).1 hDerivSixZero
    (fun _ a => mulVec_mem_supportedOn_of_graded (γ.G_le_heightSubmodule d2).2 a (SecondAuxIndex.lattice_add_mem2 Λ)) (mul_mem hg hCombinedCost) (fun A _ _ J ρ sj r1 _ hImageEq hImageSpec y theta_mem_projective_cone p p' p1 p2 => by
      have hGammaMap := γ.map (algebraMap O A)
      have s2 := map_mem_group (algebraMap O A) γ.two d2
      have mulVec_eq_zero_of_det_ne_zero := congrArg (algebraMap O A).mapMatrix d3
      have hMapEq := congrArg (algebraMap O A).mapMatrix hDPow
      have hLift := twistedNorm_conj (g := (algebraMap O A).mapMatrix g) ρ p1 e
      rw [p2, ← map_twistedNorm r1, hn, map_one, mul_one, show ρ ^ e = 1 from RingHom.ext (sj.forall.2 fun a => by
        rw [RingHom.coe_pow, ← Function.Semiconj.iterate_right (fun a => (RingHom.congr_fun r1 a).symm) e a, ← RingHom.coe_pow, t1]; rfl)] at hLift
      rw [mul_supported, ← r1, ← mul_supported] at mulVec_eq_zero_of_det_ne_zero
      rw [map_pow, map_one] at hMapEq
      generalize (algebraMap O A).mapMatrix d = D at *
      let S : ℕ → Vec2 n A := fun m => m.rec 0 fun _ v => y + D *ᵥ (ρ ∘ v)
      have S1 : ∀ m, S m ∈ idealSupportedVectors H Λ J ∧ digitIndex ρ ((1 + ad H.L A y) * D) m = (1 + ad H.L A (S m)) * D ^ m := fun m =>
        m.rec ⟨zero_mem _, by simp [digitIndex, S, ad_zero]⟩ fun m ih =>
          have a := twisted_mulVec_mem_idealSupported ρ hImageSpec (fun _ a => mulVec_mem_supportedOn_of_graded (hGammaMap.G_le_heightSubmodule s2).2 a (SecondAuxIndex.lattice_add_mem2 Λ)) ih.1
          ⟨add_mem theta_mem_projective_cone a, by
            rw [digitIndex, ih.2, map_mul, map_pow, mulVec_eq_zero_of_det_ne_zero, map_add, map_one, ad_map_ringHom, mul_assoc, ← mul_assoc D, mul_add, (hGammaMap.G_le_heightSubmodule s2).1, mul_one,
              ← one_add_mul, ← mul_assoc, ← mul_assoc, one_add_ad_mul_one_add_ad hImageEq theta_mem_projective_cone a, mul_assoc, pow_succ']⟩
      have hSZero : S e = 0 := hGammaMap.inj (add_eq_left.1 (((S1 e).2.trans (by rw [hMapEq, mul_one])).symm.trans (hLift.trans p1)))
      obtain ⟨r, hr⟩ := (map_natCast (algebraMap O A) e ▸ hOkAux.map (algebraMap O A)).exists_left_inv
      have hSumShift := (Finset.sum_range_succ S e).symm.trans (Finset.sum_range_succ' S e)
      rw [hSZero, show S 0 = 0 from rfl, add_zero, add_zero] at hSumShift
      refine ⟨-r • ∑ m ∈ Finset.range e, S m, Submodule.smul_mem _ _ (sum_mem fun m _ => (S1 m).1), ?_⟩
      rw [show ρ ∘ (-r • ∑ m ∈ Finset.range e, S m) = -r • ∑ m ∈ Finset.range e, ρ ∘ S m from funext fun i => by
        simp [left_inv_eq_right_inv (show ρ r * e = 1 by rw [← map_natCast ρ, ← map_mul, hr, map_one]) ((mul_comm _ _).trans hr)],
        mulVec_smul, mulVec_sum, hSumShift]
      simp only [S, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_add, ← Nat.cast_smul_eq_nsmul A, smul_smul, neg_mul, hr]
      module) a1 (congrMod_iff_quotient_map_eq.2 (show (residue O).mapMatrix _ = (residue O).mapMatrix _ by
        rw [map_mul, map_mul, hAMap2, mul_one, mul_supported, ← hResidueComp, d1, mapMatrix_tensorPow, SecondAuxIndex.tensorPow_eq_torusElt]
        exact congrArg (SecondAuxIndex.torusElement2 H · * _) (funext fun j => Units.ext (by simp [← hν]))))
  exact ⟨k, hAdjointPairs, _, d1 ▸ hKAddTwo⟩

end PureShimura2.FiniteGrowthAlgebra
