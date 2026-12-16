/- Reading edition
Develops weight-filtered approximations of automorphisms and the submonoid of images of
integral automorphisms, then peels Frobenius-twisted unipotent matrices level by level
into that submonoid.
-/

import P.PureShimura.P.PadicUnitsAndFrobeniusFixedPoints
import P.PureShimura.W.WeylTransportAndBruhatResidueSplitting
import P.PureShimura.U.UniformizerDataAndCoweightUniqueness

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusLiftNormalForm
open Matrix PureShimura2.L PureShimura2.FiniteGrowthAlgebra
open Transfer4 (WeightedLieData)
open Lie (isAutomorphismMatrix)
open SecondAuxIndex (AdmissibleRing IsUniformizer2 torusElement2)
variable {n l k : ℕ} {H : WeightedLieData n l} {R O : Type} [CommRing R] [CommRing O] {Λ : AuxVar2 l} {ρ μ : Fin l → ℤ} {S : Set (Fin l → ℤ)}
  {g g' u w : SquareMatrix n R} {y y' : Vec2 n R} {M : SquareMatrix n O} {f : O →+* R}
theorem lattice_add_mem : ∀ v ∈ (Λ : Set (Fin l → ℤ)), ∀ w ∈ (Λ : Set (Fin l → ℤ)), v + w ∈ (Λ : Set (Fin l → ℤ)) := fun _ a _ b => add_mem a b
theorem mapMatrix_injective_of_injective (bounds_pull : Function.Injective f) : Function.Injective (f.mapMatrix : SquareMatrix n O → SquareMatrix n R) := fun _ _ h => Matrix.map_injective bounds_pull h
theorem mapMatrix_mem2 (f : O →+* R) (h : M ∈ TaggedSlotIndex H O S) : f.mapMatrix M ∈ TaggedSlotIndex H R S := fun i j e => by
  rw [RingHom.mapMatrix_apply, map_apply, h i j e, map_zero]
theorem mem_of_map_mem_injective (bounds_pull : Function.Injective f) (h : f.mapMatrix M ∈ TaggedSlotIndex H R S) : M ∈ TaggedSlotIndex H O S := fun i j e =>
  bounds_pull ((h i j e).trans f.map_zero.symm)
theorem mapMatrix_ad3 (f : O →+* R) (y : Vec2 n O) : f.mapMatrix (ad H.L O y) = ad H.L R (f ∘ y) := by
  ext; simp [ad, Matrix.sum_apply]
theorem of_injective_mapMatrix (bounds_pull : Function.Injective f) (h : harm H.L (f.mapMatrix M)) : harm H.L M :=
  homogeneous_trans fun i => sub_eq_zero.1 (mapMatrix_injective_of_injective bounds_pull (by rw [map_ad_intertwiner_defect, h, sub_self, map_zero]))
theorem mul_mem17 (a : isAutomorphismMatrix H.L g) (b : isAutomorphismMatrix H.L g') : isAutomorphismMatrix H.L (g * g') := ⟨a.1.mul b.1, harm.mul a.2 b.2⟩
theorem map_mapMatrix (f : O →+* R) (a : isAutomorphismMatrix H.L M) : isAutomorphismMatrix H.L (f.mapMatrix M) := ⟨a.1.map _, homRep_map f a.2⟩
theorem exists_inverse_mem2 (a : isAutomorphismMatrix H.L g) : ∃ g', isAutomorphismMatrix H.L g' ∧ g * g' = 1 ∧ g' * g = 1 :=
  let ⟨u, e⟩ := a.1; ⟨u⁻¹.1, ⟨u⁻¹.isUnit, harm.inv2 a.2 (e ▸ u.mul_inv)⟩, e ▸ u.mul_inv, e ▸ u.inv_mul⟩
theorem commute_weight_diagonal (h : g ∈ TaggedSlotIndex H R (hPrimeCase Λ μ)) (d : ℤ → R) : (g * diagonal fun i => d (H.wt i ⬝ᵥ μ)) = (diagonal fun i => d (H.wt i ⬝ᵥ μ)) * g := by
  ext a b
  rw [mul_diagonal, diagonal_mul, mul_comm]
  by_cases c : H.wt a - H.wt b ∈ hPrimeCase Λ μ
  · rw [show H.wt a ⬝ᵥ μ = H.wt b ⬝ᵥ μ from sub_eq_zero.1 ((sub_dotProduct _ _ μ).symm.trans (SecondAuxIndex.mem_kernel_lattice_iff.1 c).2)]
  · rw [h a b c, mul_zero, mul_zero]

variable (H Λ ρ k) in
def SameWeightHeightLe (g : SquareMatrix n R) (y : Vec2 n R) : Prop := ad H.L R y ∈ TaggedSlotIndex H R (affineLineGrading Λ ρ k) ∧ g - 1 - ad H.L R y ∈ TaggedSlotIndex H R (affineLineGrading Λ ρ (k + 1))
theorem SameWeightHeightLe.sub2 (h : SameWeightHeightLe k H Λ ρ g y) : g - 1 ∈ TaggedSlotIndex H R (affineLineGrading Λ ρ k) := by simpa using add_mem (mem_affineLineGrading_of_le h.2 k.le_succ) h.1
theorem SameWeightHeightLe.mul (h : SameWeightHeightLe k H Λ ρ g y) (h' : SameWeightHeightLe k H Λ ρ g' y') : SameWeightHeightLe k H Λ ρ (g * g') (y + y') :=
  ⟨by rw [ad_add]; exact add_mem h.1 h'.1, by
    rw [ad_add, show g * g' - 1 - (ad H.L R y + ad H.L R y') = g - 1 - ad H.L R y + (g' - 1 - ad H.L R y') + (g - 1) * (g' - 1) by noncomm_ring]
    exact add_mem (add_mem h.2 h'.2) (mem_affineLineGrading_of_le (mul_mem_affineLineGrading lattice_add_mem h.sub2 h'.sub2) (by omega))⟩
theorem SameWeightHeightLe.map {y : Vec2 n O} (h : SameWeightHeightLe k H Λ ρ M y) (f : O →+* R) : SameWeightHeightLe k H Λ ρ (f.mapMatrix M) (f ∘ y) :=
  ⟨mapMatrix_ad3 f y ▸ mapMatrix_mem2 f h.1, by have := mapMatrix_mem2 f h.2; rwa [map_sub, map_sub, map_one, mapMatrix_ad3] at this⟩
theorem SameWeightHeightLe.ex (γ : TaggedIndex H R) (h : harm H.L g) (e : g - 1 ∈ TaggedSlotIndex H R (affineLineGrading Λ ρ k)) : ∃ y, SameWeightHeightLe k H Λ ρ g y := exists_ad_approx_of_automorphism γ (by simpa using h) e
theorem SameWeightHeightLe.huSpec3 (γ : TaggedIndex H R) (h : SameWeightHeightLe k H Λ ρ g y) (h' : SameWeightHeightLe k H Λ ρ g y') {i} (hi : H.wt i ∉ affineLineGrading Λ ρ (k + 1)) : y i = y' i :=
  sub_eq_zero.1 (γ.apply_eq_zero_of_ad_mem (y := y - y') (by have := sub_mem h'.2 h.2; rwa [sub_sub_sub_cancel_left, ← ad_sub] at this) hi)
theorem SameWeightHeightLe.exp (γ : TaggedIndex H R) (hy : ∀ i, H.wt i ∉ affineLineGrading Λ ρ k → y i = 0) : ∃ u ∈ Upper H Λ ⊤ ρ, SameWeightHeightLe k H Λ ρ u y :=
  let ⟨u, a, b⟩ := γ.exists_upper_lifting_ad hy; ⟨u, a, ad_mem_graded_of_support hy, b⟩

variable (H f) in
def integralAutomorphImage : Submonoid (SquareMatrix n R) where
  carrier := {g | ∃ M, isAutomorphismMatrix H.L M ∧ f.mapMatrix M = g}
  one_mem' := ⟨1, ⟨isUnit_one, limMatrix_const_one⟩, map_one _⟩
  mul_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a * b, mul_mem17 ha hb, map_mul _ _ _⟩
theorem exists_inverse_mem_image (h : g ∈ integralAutomorphImage H f) : ∃ g' ∈ integralAutomorphImage H f, g * g' = 1 ∧ g' * g = 1 := by
  obtain ⟨M, a, rfl⟩ := h
  obtain ⟨M', b, c, d⟩ := exists_inverse_mem2 a
  exact ⟨_, ⟨M', b, rfl⟩, by rw [← map_mul, c, map_one], by rw [← map_mul, d, map_one]⟩
theorem mem_image_of_mul_mem (h : g * g' ∈ integralAutomorphImage H f) (h' : g' ∈ integralAutomorphImage H f) : g ∈ integralAutomorphImage H f := by
  obtain ⟨a, b, c, -⟩ := exists_inverse_mem_image h'
  have := mul_mem h b
  rwa [mul_assoc, c, mul_one] at this
theorem mem_image_of_entries_in_range (γ : TaggedIndex H O) (bounds_pull : Function.Injective f) (h : isAutomorphismMatrix H.L g) (e : ∀ a b, ∃ y, f y = g a b) : g ∈ integralAutomorphImage H f := by
  choose M hM using e
  obtain rfl : f.mapMatrix (of M) = g := Matrix.ext hM
  obtain ⟨g', -, c, -⟩ := exists_inverse_mem2 h
  have := congrArg det (harm.killingMatrix2 h.2 c)
  rw [det_mul, det_mul, det_transpose, ← RingHom.map_det, killing_det_cast, ← map_intCast f, ← killing_det_cast, ← map_mul, ← map_mul] at this
  exact ⟨_, ⟨(isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right ((bounds_pull this).symm ▸ γ.killingMatrix2)), of_injective_mapMatrix bounds_pull h.2⟩, rfl⟩

section
variable {φ : O →+* O} {ψ : R →+* R} {c : ℚ →+* R} (hψ : ∀ a, ψ (f a) = f (φ a))
include hψ
theorem frobenius_map_mem_image (h : g ∈ integralAutomorphImage H f) : ψ.mapMatrix g ∈ integralAutomorphImage H f := by
  obtain ⟨M, a, rfl⟩ := h
  exact ⟨_, map_mapMatrix φ a, Matrix.ext fun _ _ => (hψ _).symm⟩
omit hψ in
theorem frobenius_fixes_rational_matrix (g : SquareMatrix n ℚ) : ψ.mapMatrix (c.mapMatrix g) = c.mapMatrix g :=
  Matrix.ext fun _ _ => congrFun (congrArg DFunLike.coe (Subsingleton.elim (ψ.comp c) c)) _
variable (γ : AdmissibleRing H O) (γ₀ : TaggedIndex H ℚ) (bounds_pull : Function.Injective f) (as : ∀ a b, ψ a - a = f b → ∃ q b, a = f b + c q)
include γ γ₀ bounds_pull as
omit hψ in
theorem exists_upper_mul_mem_affineLineGrading_succ (hu : u ∈ Upper H Λ ⊤ ρ) (hw : w ∈ integralAutomorphImage H f) (e : ψ.mapMatrix u = w * u) (hk : u - 1 ∈ TaggedSlotIndex H R (affineLineGrading Λ ρ k)) :
    ∃ v ∈ Upper H Λ ⊤ ρ, ∃ u₀ ∈ Upper H Λ ⊤ ρ, f.mapMatrix v * u * c.mapMatrix u₀ - 1 ∈ TaggedSlotIndex H R (affineLineGrading Λ ρ (k + 1)) := by
  have δ := (γ.map f).toTaggedIndex
  obtain ⟨y, hy⟩ := SameWeightHeightLe.ex δ (δ.mem_upper_iff.1 hu).1 hk
  obtain ⟨u', hu', e1, -⟩ := δ.exists_inv_mem hu
  obtain ⟨W, hW, rfl⟩ := hw
  have d := sub_mem (hy.map ψ).sub2 hk
  have hAddMem := add_mem d (mem_affineLineGrading_of_le (mul_mem_affineLineGrading lattice_add_mem d (δ.mem_upper_iff.1 hu').2) (by omega : k ≤ _))
  rw [e, mul_sub, mul_one, add_sub_cancel, sub_sub_sub_cancel_right, sub_mul, mul_assoc, e1, mul_one] at hAddMem
  obtain ⟨y', hy'⟩ := SameWeightHeightLe.ex γ.toTaggedIndex hW.2 (mem_of_map_mem_injective bounds_pull (by rw [map_sub, map_one]; exact hAddMem))
  have : ∀ i, ∃ q b, (H.wt i ∉ affineLineGrading Λ ρ k → q = 0 ∧ b = 0) ∧ (H.wt i ∉ affineLineGrading Λ ρ (k + 1) → y i = f b + c q) := fun i => by
    by_cases h : H.wt i ∈ affineLineGrading Λ ρ k ∧ H.wt i ∉ affineLineGrading Λ ρ (k + 1)
    · have z := (hy'.map f).mul hy
      rw [← e] at z
      have z := SameWeightHeightLe.huSpec3 δ (hy.map ψ) z h.2
      obtain ⟨q, b, a⟩ := as (y i) (y' i) (sub_eq_of_eq_add z)
      exact ⟨q, b, fun a => absurd h.1 a, fun _ => a⟩
    · exact ⟨0, 0, fun _ => ⟨rfl, rfl⟩, fun a => by rw [δ.apply_eq_zero_of_ad_mem hy.1 fun b => h ⟨b, a⟩, map_zero, map_zero, add_zero]⟩
  choose q b h0 h1 using this
  obtain ⟨v, hWitness, l1⟩ := SameWeightHeightLe.exp γ.toTaggedIndex (y := -b) fun i a => neg_eq_zero.2 (h0 i a).2
  obtain ⟨u₀, hu0Mem, hu0Eq⟩ := SameWeightHeightLe.exp γ₀ (y := -q) fun i a => neg_eq_zero.2 (h0 i a).1
  have := add_mem (((l1.map f).mul hy).mul (hu0Eq.map c)).2 (ad_mem_graded_of_support (y := f ∘ (-b) + y + c ∘ (-q)) fun i a => by simp [h1 i a])
  exact ⟨v, hWitness, u₀, hu0Mem, by rwa [sub_add_cancel] at this⟩
theorem peel (hu : u ∈ Upper H Λ ⊤ ρ) (hw : w ∈ integralAutomorphImage H f) (e : ψ.mapMatrix u = w * u) :
    ∃ u₀ ∈ Upper H Λ ⊤ ρ, u * c.mapMatrix u₀ ∈ integralAutomorphImage H f := by
  have ia : ∀ v ∈ Upper H Λ (⊤ : Subring O) ρ, f.mapMatrix v ∈ integralAutomorphImage H f := fun v a => ⟨v, γ.toTaggedIndex.mem_lieAut_of_mem_G (upper_le_G a), rfl⟩
  have : ∀ k, ∃ v ∈ Upper H Λ ⊤ ρ, ∃ u₀ ∈ Upper H Λ ⊤ ρ, f.mapMatrix v * u * c.mapMatrix u₀ - 1 ∈ TaggedSlotIndex H R (affineLineGrading Λ ρ k) := fun k => by
    induction k with
    | zero => exact ⟨1, one_mem _, 1, one_mem _, by rw [map_one, map_one, one_mul, mul_one]; exact ((γ.map f).mem_upper_iff.1 hu).2⟩
    | succ k ih =>
      obtain ⟨v, hWitness, u₀, h₀, h⟩ := ih
      obtain ⟨v', a, -, b⟩ := exists_inverse_mem_image (ia v hWitness)
      obtain ⟨v₁, hv₁, u₁, h₁, h⟩ := exists_upper_mul_mem_affineLineGrading_succ γ γ₀ bounds_pull as (mul_mem (mul_mem (map_mem_unipotent f γ.two hWitness) hu) (map_mem_unipotent c γ₀.two h₀))
        (mul_mem (mul_mem (frobenius_map_mem_image hψ (ia v hWitness)) hw) a) (by
          rw [map_mul, map_mul, frobenius_fixes_rational_matrix, e]; simp only [mul_assoc]; rw [← mul_assoc v', b, one_mul]) h
      exact ⟨_, mul_mem hv₁ hWitness, _, mul_mem h₀ h₁, by simpa only [map_mul, mul_assoc] using h⟩
  obtain ⟨B, hB⟩ := Finite.exists_le fun x : Fin n × Fin n => ((H.wt x.1 - H.wt x.2) ⬝ᵥ ρ).toNat
  obtain ⟨v, hWitness, u₀, h₀, h⟩ := this B
  obtain ⟨v', a, -, b⟩ := exists_inverse_mem_image (ia v hWitness)
  have z : f.mapMatrix v * u * c.mapMatrix u₀ = 1 := sub_eq_zero.1 (Matrix.ext fun i j => h i j fun a => by
    have := a.2; have := hB (i, j); dsimp only at this; omega)
  exact ⟨u₀, h₀, by rwa [← one_mul (u * _), ← b, mul_assoc, ← mul_assoc _ u, z, mul_one]⟩
end

theorem dual_apply_sum_mul_eval {F : Type} [Field F] {f : O →+* F} {φ : O →+* O} {ψ : F →+* F} {c : ℚ →+* F} (hψ : ∀ a, ψ (f a) = f (φ a))
    (γ : AdmissibleRing H O) (γ₀ : TaggedIndex H ℚ) (bounds_pull : Function.Injective f) (as : ∀ a b, ψ a - a = f b → ∃ q b, a = f b + c q)
    {V : ValuationSubring F} (hV : ∀ a, a ∈ V ↔ ∃ b, f b = a) {ϖ : ℚˣ}
    (hUnitDecomp : ∀ a : Fˣ, ∃ (r : ℤ) (u : Oˣ), a = Units.map c ϖ ^ r * Units.map f.toMonoidHom u) {g w k : SquareMatrix n F} (hg : isAutomorphismMatrix H.L g)
    (hk : k ∈ G H ⊤ ⊤) (e1 : g = f.mapMatrix M * k) (hs : g ∈ TaggedSlotIndex H F (hPrimeCase ⊤ μ)) (hw : w ∈ integralAutomorphImage H f) (e : ψ.mapMatrix g = w * g) :
    ∃ m ∈ G H (hPrimeCase ⊤ μ) ⊤, g * c.mapMatrix m ∈ integralAutomorphImage H f := by
  have δ := (γ.map f).toTaggedIndex
  have mappedSeq : AdmissibleRing H V.toSubring := γ.map (f.codRestrict V.toSubring fun a => (hV _).2 ⟨a, rfl⟩)
  have GluedVertex : ∀ {Λ g}, g ∈ G H Λ V.toSubring → g ∈ integralAutomorphImage H f := fun h => mem_image_of_entries_in_range γ.toTaggedIndex bounds_pull (δ.mem_lieAut_of_mem_G h) fun a b => (hV _).1 (G_entries_mem mappedSeq.two h a b)
  obtain ⟨ρ, hRho, r1, -⟩ := γ.standard_statement.refine μ
  obtain ⟨k', hk', hkPrimeSpec, -⟩ := δ.G_le_units hk
  obtain ⟨u, hu, t, ht, k₀, hk₀, rfl⟩ := mappedSeq.exists_decomp4 (μ := ρ) (fun i a _ => hRho i a) hk'
  have z : ∀ v ∈ hPrimeCase ⊤ μ, v ∈ (⊤ : AuxVar2 l) ∧ v ⬝ᵥ μ = 0 := fun v => SecondAuxIndex.mem_kernel_lattice_iff.1
  obtain ⟨m, hm, N, hN, e2⟩ := δ.mem_parabolic_rev z (mul_mem (δ.unipotent_le_parabolic z (fun v a b => SecondAuxIndex.mem_kernel_lattice_iff.2 ⟨a, b⟩) r1 hu) (δ.mem_parabolic_of_levi z (T_le_G ht)))
  obtain ⟨_, ⟨K, -, rfl⟩, hKMem, -⟩ := exists_inverse_mem_image (GluedVertex hk₀)
  have hMulEq : g * m * N = f.mapMatrix (M * K) := by
    rw [map_mul, mul_assoc, ← e2, e1, mul_assoc, ← mul_one (u * t), ← hKMem, ← mul_assoc (u * t), ← mul_assoc k, hkPrimeSpec, one_mul]
  have hRestrictMem := mul_mem_graded_of_add_mem hs (SecondAuxIndex.mem_weightSpace_of_mem hm) lattice_add_mem
  have hgmMem : g * m ∈ integralAutomorphImage H f := mem_image_of_entries_in_range γ.toTaggedIndex bounds_pull (mul_mem17 hg (δ.mem_lieAut_of_mem_G hm)) fun a b => by
    by_cases h : H.wt a - H.wt b ∈ hPrimeCase ⊤ μ
    · have := mul_mem_graded_of_add_mem (S'' := {v | 0 < v ⬝ᵥ μ}) hRestrictMem (δ.mem_upper_iff.1 hN).2
        (fun v x w y => by rw [Set.mem_setOf_eq, add_dotProduct, (z v x).2, zero_add]; exact y.2) a b (z _ h).2.not_gt
      rw [mul_sub, mul_one, hMulEq, Matrix.sub_apply, sub_eq_zero] at this
      exact ⟨_, this⟩
    · exact ⟨0, by rw [map_zero, hRestrictMem a b h]⟩
  obtain ⟨u, hu, t, ht, k₁, hk₁, rfl⟩ := mappedSeq.exists_decomp4 (μ := ρ) (fun i a _ => hRho i a) hm
  obtain ⟨τ, -, rfl⟩ := SecondAuxIndex.mem_torus_iff.1 ht
  choose r ε hτ using fun k => hUnitDecomp (τ k)
  have hTauEq : torusElement2 H τ = H.scale2 r (Units.map c ϖ) * torusElement2 H fun k => Units.map f.toMonoidHom (ε k) := by
    rw [SecondAuxIndex.tensorPow_eq_torusElt, SecondAuxIndex.torusElement_mul]; exact congrArg _ (funext hτ)
  obtain ⟨y, hy, hyEq⟩ := SecondAuxIndex.torus_mul_unipotent_eq (SecondAuxIndex.torusElt_mem_torus2 (-r) (Units.map c ϖ)) hu
  have hConj : u * H.scale2 r (Units.map c ϖ) = H.scale2 r (Units.map c ϖ) * y := by
    rw [← one_mul u, ← SecondAuxIndex.tensorPow_mul_neg (H := H) r (Units.map c ϖ), mul_assoc _ _ u, hyEq, mul_assoc, mul_assoc,
      mul_eq_one_comm.1 (SecondAuxIndex.tensorPow_mul_neg (H := H) (R := F) r (Units.map (c : ℚ →* F) ϖ)), mul_one]
  rw [hTauEq, ← mul_assoc, ← mul_assoc u, hConj, ← mul_assoc, ← mul_assoc, ← mapMatrix_tensorPow] at hgmMem
  have hProdMem := mem_image_of_mul_mem (mem_image_of_mul_mem hgmMem (GluedVertex hk₁)) (GluedVertex (Λ := ⊤) (T_le_G (SecondAuxIndex.mem_torus_iff.2
    ⟨_, fun k => ⟨(hV _).2 ⟨_, rfl⟩, (hV _).2 ⟨(ε k)⁻¹.1, rfl⟩⟩, rfl⟩)))
  obtain ⟨y', hy', hyPrimeSpec, -⟩ := δ.exists_inv_mem hy
  obtain ⟨a, ha, -, a1⟩ := exists_inverse_mem_image (frobenius_map_mem_image hψ hProdMem)
  obtain ⟨u₀, h₀, hu0Spec⟩ := peel hψ γ γ₀ bounds_pull as hy' (mul_mem (mul_mem ha hw) hProdMem) (by
    rw [← one_mul (ψ.mapMatrix y'), ← a1, mul_assoc, ← map_mul, mul_assoc _ y, hyPrimeSpec, mul_one, map_mul, frobenius_fixes_rational_matrix, e]
    simp only [mul_assoc, hyPrimeSpec, mul_one])
  have := mul_mem hProdMem hu0Spec
  rw [← mul_assoc, mul_assoc _ y, hyPrimeSpec, mul_one, mul_assoc, ← map_mul] at this
  exact ⟨_, mul_mem (T_le_G (SecondAuxIndex.torusElt_mem_torus2 r ϖ)) (upper_le_G h₀), this⟩

end PureShimura2.FrobeniusLiftNormalForm
