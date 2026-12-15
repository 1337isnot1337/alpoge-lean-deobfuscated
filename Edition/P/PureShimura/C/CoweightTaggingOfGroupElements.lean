/- Reading edition
Tags group elements written as unipotent times integral torus times a coweight power,
proves the tag is additive and stable under maps and conjugation, and shows tags differ by
coroot-lattice elements.
-/

import P.PureShimura.C.CorootLatticeAndWeylRepresentatives
import P.PureShimura.R.RamifiedTowersAndGaloisTwisting
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal
open Matrix PureShimura2.L SecondAuxIndex
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {Λ Λ' : AuxVar2 l} {ν μ ρ q q' : Fin l → ℤ}
section
variable {R : Type} [CommRing R] {A : Subring R} {g g' : SquareMatrix n R} {ϖ : Rˣ}
variable (H R) in
structure degreeFactor3 : Prop where
  x : IsGoodRing H R
  d : AdmissibleRing H R
theorem degreeFactor3.map (γ : degreeFactor3 H R) {R' : Type} [CommRing R'] (φ : R →+* R') : degreeFactor3 H R' := ⟨γ.x.map φ, γ.d.map φ⟩
theorem degreeFactor3.top (γ : degreeFactor3 H R) : degreeFactor3 H (⊤ : Subring R) := γ.map (Subring.topEquiv (R := R)).symm.toRingHom
theorem torus_mem_top (h : g ∈ T H A) : g ∈ T H ⊤ := let ⟨u, _, e⟩ := mem_torus_iff.1 h; e ▸ torusElement_mem_torus u
theorem coweight_zero_eq_one : H.scale2 0 ϖ = 1 := by simp [WeightedLieData.scale2]
theorem tensorPow_neg_mul (ν) (ϖ : Rˣ) : H.scale2 (-ν) ϖ * H.scale2 ν ϖ = 1 := mul_eq_one_comm.1 (tensorPow_mul_neg ν ϖ)
theorem coweight_conj_apply (a b : Fin l → ℤ) (g : SquareMatrix n R) (i j) :
    (H.scale2 a ϖ * g * H.scale2 b ϖ) i j = g i j * (ϖ ^ (H.wt i ⬝ᵥ a + H.wt j ⬝ᵥ b)).1 := by
  rw [WeightedLieData.scale2, WeightedLieData.scale2, mul_diagonal, diagonal_mul, _root_.zpow_add, Units.val_mul]
  ring
theorem coweight_conj_mem_unipotent {Ψ} (h : g ∈ U H ⊤ Ψ) : H.scale2 (-ν) ϖ * g * H.scale2 ν ϖ ∈ U H ⊤ Ψ := by
  obtain ⟨y, a, b⟩ := torus_mul_unipotent_eq (torusElt_mem_torus2 (-ν) ϖ) h
  rwa [b, mul_assoc, tensorPow_neg_mul, mul_one]
theorem model_hom_ext_of_projection (δ : AdmissibleRing H R) {u s u' a t a' : SquareMatrix n R} (h1 : u ∈ Upper H Λ ⊤ (-ρ)) (hm : harm H.L s)
    (h0 : s * HasIntegralGrading H R 0 = HasIntegralGrading H R 0 * s * HasIntegralGrading H R 0) (h3 : u' ∈ Upper H Λ ⊤ ρ) (k1_2 : a ∈ Upper H Λ ⊤ (-ρ)) (k2 : t ∈ T H ⊤)
    (hLower8 : a' ∈ Upper H Λ ⊤ ρ) (e : u * s * u' = a * t * a') : u = a ∧ s = t ∧ u' = a' := by
  obtain ⟨b, hScaledLe, hTagCapacity⟩ := exists_inv_mem δ.toTaggedIndex k1_2
  obtain ⟨c, c1, c2⟩ := exists_inv_mem δ.toTaggedIndex h3
  have f : b * u * s = t * (a' * c) := by
    rw [← mul_one (b * u * s), ← c2, ← mul_assoc, mul_assoc b, mul_assoc b, e, ← mul_assoc, ← mul_assoc,
      mul_eq_one_comm.1 hTagCapacity, one_mul, mul_assoc]
  obtain rfl := δ.target_matches hm h0 (SecondAuxIndex.T_le_G (Λ := Λ) k2) (torus_weight_preserving k2) (mul_mem hScaledLe h1) (mul_mem hLower8 c1) f
  obtain ⟨y, theta_mem_projective_cone, y2⟩ := torus_mul_unipotent_eq k2 (mul_mem hLower8 c1)
  have us : IsUnit s := (SecondAuxIndex.T_le_units k2).elim fun _ h => IsUnit.of_mul_eq_one _ h.2
  obtain rfl : u = a := by
    rw [← one_mul u, ← hTagCapacity, mul_assoc, upper_inter_opposite_eq_one δ.toTaggedIndex (us.mul_right_cancel (f.trans y2) ▸ theta_mem_projective_cone) (mul_mem hScaledLe h1), mul_one]
  exact ⟨rfl, rfl, ((IsUnit.of_mul_eq_one _ hTagCapacity).mul us).mul_left_cancel e⟩
theorem exists_opposite_factorization (γ : TaggedIndex H R) (r : IsRegularCoweight H Λ ρ) (h : g ∈ Upper H Λ ⊤ ν) : ∃ u ∈ Upper H Λ ⊤ (-ρ), ∃ u' ∈ Upper H Λ ⊤ ρ, g = u * u' := by
  obtain ⟨s, a, -, b⟩ := exists_list_nodup_mem_iff (H := H) (affineLineGrading Λ ν 0 ∩ {v | 0 < v ⬝ᵥ -ρ})
  obtain ⟨s', a', -, b'⟩ := exists_list_nodup_mem_iff (H := H) (affineLineGrading Λ ν 0 ∩ {v | 0 < v ⬝ᵥ ρ})
  obtain ⟨y, ⟨-, rfl⟩, -⟩ := γ.change_support_weight_bound (lattice_add_mem2 Λ) (s := s ++ s') (a.append a' fun i c c' => by
    have c1 : 0 < H.wt i ⬝ᵥ -ρ := ((b i).1 c).2
    have c2 : 0 < H.wt i ⬝ᵥ ρ := ((b' i).1 c').2
    rw [dotProduct_neg] at c1
    omega) (fun i => by
      rw [List.mem_append, b, b']
      refine ⟨fun c => c.elim And.left And.left, fun c => (r i (ne_zero_of_mem_level c) c.1).lt_or_gt.imp (fun d => ⟨c, ?_⟩) fun d => ⟨c, d⟩⟩
      rwa [Set.mem_setOf, dotProduct_neg, neg_pos]) ((mem_upper_iff_homogeneous γ).1 h)
  exact ⟨F H s y, ordered_product_mem fun i c => rootElt_mem_upper ((b i).1 c).1.1 ((b i).1 c).2 trivial, F H s' y,
    ordered_product_mem fun i c => rootElt_mem_upper ((b' i).1 c).1.1 ((b' i).1 c).2 trivial, by simp [F]⟩
theorem unipotent_mul_absorb_upper (γ : TaggedIndex H R) (σ : Std H) {Z : Set (SquareMatrix n R)} (hDataZ : ∀ i j, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i + H.wt j = 0 → ∀ a,
    ∀ z ∈ Z, ∃ b, ∃ z' ∈ Z, x H i a * z = x H j b * z') (r : IsRegularCoweight H Λ μ) (h : g ∈ U H ⊤ Λ) (h' : g' ∈ Z) :
    ∃ u ∈ Upper H Λ ⊤ μ, ∃ z ∈ Z, g * g' = u * z := by
  have := unipotent_induction (P := fun g => ∀ u ∈ Upper H Λ (⊤ : Subring R) μ, ∀ z ∈ Z, ∃ u' ∈ Upper H Λ (⊤ : Subring R) μ, ∃ z' ∈ Z,
      g * (u * z) = u' * z')
    (fun u a z b => ⟨u, a, z, b, one_mul _⟩) (fun i a b c _ u d z f => ?_) (fun a b pa pb u d z f => ?_) h 1 (one_mem _) g' h'
  · rwa [one_mul] at this
  · by_cases k : 0 < H.wt i ⬝ᵥ μ
    · exact ⟨_, mul_mem (rootElt_mem_upper (Λ := Λ) b k trivial) d, z, f, (mul_assoc _ _ _).symm⟩
    obtain ⟨u1, p1, hOneLeZ2, p2, hStep16⟩ := exists_upper_mul_comm γ σ hDataZ r.neg2 r d f
    rw [hStep16, ← mul_assoc]
    exact exists_upper_mul_comm γ σ hDataZ r r.neg2 (mul_mem (rootElt_mem_upper (Λ := Λ) b (by have := r i a b; rw [dotProduct_neg]; omega) trivial) p1) p2
  · obtain ⟨u1, p1, hOneLeZ2, p2, hStep16⟩ := pb u d z f
    rw [mul_assoc, hStep16]
    exact pa u1 p1 hOneLeZ2 p2
variable {R' : Type} [CommRing R'] (φ : R →+* R')
theorem mapMatrix_ad_mul (g : SquareMatrix n R) (y) : φ.mapMatrix (ad H.L R (g *ᵥ y) * g) = ad H.L R' (g.map φ *ᵥ fun i => φ (y i)) * g.map φ := by
  rw [map_mul, SecondAuxIndex.ad_map_ringHom]
  exact congrArg (ad H.L R' · * _) (funext fun i => φ.map_mulVec g y i)
theorem isHomogeneous_of_map3 (i : Function.Injective φ) (h : harm H.L (g.map φ)) : harm H.L g := fun y => map_injective i
  (show φ.mapMatrix _ = φ.mapMatrix _ by rw [mapMatrix_ad_mul, ← h, map_mul, SecondAuxIndex.ad_map_ringHom]; rfl)
theorem isHomogeneous_map (h : harm H.L g) : harm H.L (g.map φ) := homogeneous_trans fun i => by
  have := (congrArg φ.mapMatrix (h (Pi.single i 1))).trans (mapMatrix_ad_mul φ g _)
  rwa [map_mul, SecondAuxIndex.ad_map_ringHom, show (fun j => φ ((Pi.single i 1 : Vec2 n R) j)) = Pi.single i 1 from
    funext fun j => by by_cases e : j = i <;> simp [e]] at this
variable (H Λ A ϖ) in
def IwasawaForm (g : SquareMatrix n R) (q : Fin l → ℤ) : Prop := ∃ e ∈ U H ⊤ Λ, ∃ t ∈ T H A, g = e * (t * H.scale2 q ϖ)
theorem IwasawaForm.mul (h : IwasawaForm H Λ A ϖ g q) (h' : IwasawaForm H Λ A ϖ g' q') : IwasawaForm H Λ A ϖ (g * g') (q + q') := by
  obtain ⟨⟨e, a, t, b, rfl⟩, e', a', t', b', rfl⟩ := And.intro h h'
  obtain ⟨y, c, d⟩ := torus_mul_unipotent_eq (mul_mem (torus_mem_top b) (torusElt_mem_torus2 q ϖ)) a'
  refine ⟨_, mul_mem a c, _, mul_mem b b', ?_⟩
  rw [mul_assoc, ← mul_assoc _ e', d, mul_assoc, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc _ t',
    torus_commute (torusElt_mem_torus2 q ϖ) (torus_mem_top b'), mul_assoc, tensorPow_add]
theorem IwasawaForm.scale2 (q) : IwasawaForm H Λ A ϖ (H.scale2 q ϖ) q := ⟨1, one_mem _, 1, one_mem _, by simp⟩
theorem IwasawaForm.U (h : g ∈ U H ⊤ Λ) : IwasawaForm H Λ A ϖ g 0 := ⟨g, h, 1, one_mem _, by simp [coweight_zero_eq_one]⟩
theorem IwasawaForm.Upper (h : g ∈ Upper H Λ ⊤ ν) : IwasawaForm H Λ A ϖ g 0 := .U (SecondAuxIndex.U_mono h fun _ _ a => a.1)
theorem IwasawaForm.mul20 (h : IwasawaForm H Λ A ϖ g 0) (h' : IwasawaForm H Λ A ϖ g' q) : IwasawaForm H Λ A ϖ (g * g') q := zero_add q ▸ h.mul h'
theorem IwasawaForm.mul_tag_zero_right (h : IwasawaForm H Λ A ϖ g q) (h' : IwasawaForm H Λ A ϖ g' 0) : IwasawaForm H Λ A ϖ (g * g') q := add_zero q ▸ h.mul h'
theorem IwasawaForm.G (h : g ∈ G H Λ A) : IwasawaForm H Λ A ϖ g 0 := SecondAuxIndex.G_induction (P := (IwasawaForm H Λ A ϖ · 0))
  (fun u a => ⟨1, one_mem _, _, mem_torus_iff.2 ⟨u, a, rfl⟩, by simp [coweight_zero_eq_one]⟩) (fun _ a b _ _ => .U (SecondAuxIndex.rootElt_mem_U a b trivial))
  (fun _ _ => .mul20) h
theorem IwasawaForm.mem_G (h : IwasawaForm H Λ A ϖ g q) : g ∈ FiniteGrowthAlgebra.G H Λ ⊤ :=
  let ⟨_, a, _, b, e⟩ := h; e ▸ mul_mem (U_le_G a) (SecondAuxIndex.T_le_G (mul_mem (torus_mem_top b) (torusElt_mem_torus2 q ϖ)))
theorem IwasawaForm.inv2 (γ : TaggedIndex H R) (h : IwasawaForm H Λ A ϖ g q) (e : g * g' = 1) : IwasawaForm H Λ A ϖ g' (-q) := by
  obtain ⟨u, a, t, b, rfl⟩ := h
  obtain ⟨u', a', f⟩ := exists_inv_mem γ a
  obtain ⟨t', b', f'⟩ := SecondAuxIndex.T_le_units b
  rw [left_inv_eq_right_inv (mul_eq_one_comm.1 e) (mul_inv_pair f (mul_inv_pair f' (tensorPow_mul_neg q ϖ)))]
  exact ((IwasawaForm.scale2 _).mul_tag_zero_right (.G (SecondAuxIndex.T_le_G b'))).mul_tag_zero_right (.U a')
theorem IwasawaForm.mono (h : IwasawaForm H Λ A ϖ g q) (k : ∀ i, H.wt i ∈ Λ → H.wt i ∈ Λ') : IwasawaForm H Λ' A ϖ g q :=
  let ⟨u, a, b⟩ := h; ⟨u, SecondAuxIndex.U_mono a fun i _ => k i, b⟩
theorem G_mono_lattice (h : g ∈ G H Λ A) (k : ∀ i, H.wt i ∈ Λ → H.wt i ∈ Λ') : g ∈ G H Λ' A :=
  (sup_le_sup_left (FiniteGrowthAlgebra.U_mono fun i _ => k i) _ : T H A ⊔ U H A Λ ≤ T H A ⊔ U H A Λ') h
theorem torus_map_mem {A' : Subring R'} (k : ∀ a ∈ A, φ a ∈ A') (h : g ∈ T H A) : g.map φ ∈ T H A' :=
  add_bound_le_pow (M := (T H A').comap (φ.mapMatrix : SquareMatrix n R →+* SquareMatrix n R')) (fun ν u p q => show φ.mapMatrix _ ∈ T H A' from
    mapMatrix_tensorPow φ ν u ▸ torusElt_mem_T ν (k _ p) (k _ q)) h
theorem IwasawaForm.map (h2 : IsUnit (2 : R)) {A' : Subring R'} (k : ∀ a ∈ A, φ a ∈ A') (h : IwasawaForm H Λ A ϖ g q) :
    IwasawaForm H Λ A' (Units.map φ ϖ) (g.map φ) q := by
  obtain ⟨u, a, t, b, rfl⟩ := h
  exact ⟨_, unipotent_map_top φ h2 a, _, torus_map_mem φ k b, by rw [Matrix.map_mul, Matrix.map_mul, ← mapMatrix_tensorPow]; rfl⟩
theorem IwasawaForm.change_uniformizer {otherUnit : Rˣ} (h : IwasawaForm H Λ A ϖ g 0) : IwasawaForm H Λ A otherUnit g 0 := by simpa only [IwasawaForm, coweight_zero_eq_one] using h
end
variable {K : Type} [Field K] {O : ValuationSubring K} {ϖ : Kˣ} {g g' b : SquareMatrix n K} (φ : IsUniformizer2 O ϖ)
include φ
theorem torus_eq_integral_mul_coweight (h : g ∈ T H ⊤) : ∃ q, ∃ t ∈ T H O.toSubring, g = t * H.scale2 q ϖ := by
  obtain ⟨v, -, rfl⟩ := mem_torus_iff.1 h
  choose ν ε a b using fun s => φ.fac (v s)
  exact ⟨ν, _, mem_torus_iff.2 ⟨ε, a, rfl⟩, by rw [tensorPow_eq_torusElt, torusElement_mul, mul_comm ε, show v = (fun s => ϖ ^ ν s) * ε from funext b]⟩
theorem IwasawaForm.ex (h : g ∈ FiniteGrowthAlgebra.G H Λ ⊤) : ∃ q, IwasawaForm H Λ O.toSubring ϖ g q := SecondAuxIndex.G_induction (P := fun g => ∃ q, IwasawaForm H Λ O.toSubring ϖ g q)
  (fun u _ => (torus_eq_integral_mul_coweight φ (torusElement_mem_torus u)).imp fun _ ⟨t, a, e⟩ => ⟨1, one_mem _, t, a, by rw [e, one_mul]⟩)
  (fun _ a b _ _ => ⟨0, .U (SecondAuxIndex.rootElt_mem_U a b trivial)⟩) (fun _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.mul b⟩) h
theorem IwasawaForm.powAct (γ : TaggedIndex H K) (h : g ∈ FiniteGrowthAlgebra.G H Λ ⊤) (e : g * g' = 1) (k : IwasawaForm H Λ O.toSubring ϖ b q) :
    IwasawaForm H Λ O.toSubring ϖ (g' * b * g) q := by
  obtain ⟨a, f⟩ := IwasawaForm.ex φ h
  simpa using ((f.inv2 γ e).mul k).mul f
theorem eq_zero_of_pow_mem (σ : Std H) (h : ∀ i, (ϖ ^ (H.wt i ⬝ᵥ q)).1 ∈ O.toSubring) : q = 0 :=
  let ⟨a, b⟩ := box σ (B := 0) fun i => ((φ.pow _).1 (h i)).trans_eq (zero_add _).symm
  le_antisymm b a
variable (γ' : degreeFactor3 H O.toSubring)
include γ'
theorem weyl_rep_coweight_factor (h : g ∈ weylRepresentativeSet H Λ ⊤) : ∃ q, ∃ s ∈ G H Λ O.toSubring, ∃ w, WittMultiIndex H w s ∧ g = H.scale2 q ϖ * s := by
  have γ := γ'.map O.toSubring.subtype
  obtain ⟨a, w, b, ω, c, d⟩ := h
  obtain ⟨s, s1, w', s2, mulVec_eq_zero_of_det_ne_zero⟩ := exists_G_weyl_rep γ'.x c
  obtain rfl : w' = w := AddEquiv.ext fun v => (mulVec_eq_zero_of_det_ne_zero v).trans (d v).symm
  obtain ⟨t, t1, rfl⟩ := γ.d.exists_torus_eq_mul_of_same_weyl γ.top.d.two a (mem_G_of_le le_top s1) b s2
  obtain ⟨q, t, t2, rfl⟩ := torus_eq_integral_mul_coweight φ t1
  obtain ⟨μ, e⟩ := exists_dual_of_addEquiv w' q
  have m : WittMultiIndex H w' (s * t) := s2.mul (torus_weight_preserving t2)
  exact ⟨μ, _, mul_mem s1 (SecondAuxIndex.T_le_G t2), w', m, by rw [← mul_assoc, m.scale2 e]⟩
theorem coweight_diff_mem_coroot_span (h : IwasawaForm H Λ O.toSubring ϖ g q) (h' : IwasawaForm H Λ O.toSubring ϖ g q') : q - q' ∈ rootLattice H Λ := by
  have γ := (γ'.d.map O.toSubring.subtype).toTaggedIndex
  have σ := γ'.d.standard_statement
  have r : IsRegularCoweight H Λ 1 := ones_coweight_regular σ
  obtain ⟨g', -, e⟩ := G_le_units γ h.mem_G
  obtain ⟨u, a, t, b, f⟩ := h'.mul (h.inv2 γ e)
  obtain ⟨Z, mZ⟩ : ∃ Z : Set (SquareMatrix n K), ∀ z, z ∈ Z ↔ ∃ q ∈ rootLattice H Λ, ∃ k ∈ G H Λ O.toSubring, z = H.scale2 q ϖ * k :=
    ⟨_, fun _ => Iff.rfl⟩
  have hDataZ : ∀ i j, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i + H.wt j = 0 → ∀ a, ∀ z ∈ Z, ∃ b, ∃ z' ∈ Z,
      x H i a * z = x H j b * z' := fun i j hi k1_2 e a z hz => by
    obtain ⟨q, hq, k, hk, rfl⟩ := (mZ z).1 hz
    rw [← mul_assoc, ← Units.mul_inv_cancel_left (ϖ ^ (H.wt i ⬝ᵥ q)) a, ← torusElt_mul_rootElt]
    generalize (ϖ ^ (H.wt i ⬝ᵥ q))⁻¹.1 * a = a
    by_cases ha : a ∈ O
    · exact ⟨0, _, (mZ _).2 ⟨q, hq, _, mul_mem (SecondAuxIndex.rootElt_mem_G hi k1_2 (show a ∈ O.toSubring from ha)) hk, rfl⟩, by
        rw [rootElt_zero, one_mul, mul_assoc]⟩
    obtain ⟨a, rfl⟩ : IsUnit a := isUnit_iff_ne_zero.2 fun z => ha (z ▸ zero_mem O)
    obtain ⟨m, ρ, b, c, k', k2, f⟩ := γ'.d.exists_root_decomposition_of_nonintegral hi k1_2 e a ha
    obtain ⟨s, ε, p, rfl⟩ := φ.fac a
    refine ⟨(ϖ ^ (H.wt j ⬝ᵥ q)).1 * b, _, (mZ _).2 ⟨_, add_mem hq (zsmul_mem (FiniteCoords.mem_rootLattice ⟨i, j, m, c, k1_2⟩) s), _,
      mul_mem (mul_mem (SecondAuxIndex.T_le_G (torusElt_mem_T ρ p.1 p.2)) k2) hk, rfl⟩, ?_⟩
    rw [f, ← tensorPow_add, tensorPow_zsmul, ← tensorPow_mul]
    simp only [← mul_assoc, torusElt_mul_rootElt]
  obtain ⟨y, theta_mem_projective_cone, z, hz, y2⟩ := unipotent_mul_absorb_upper γ σ hDataZ r a ((mZ t).2 ⟨0, zero_mem _, t, SecondAuxIndex.T_le_G b, by rw [coweight_zero_eq_one, one_mul]⟩)
  obtain ⟨s, s1, k, k1_2, rfl⟩ := (mZ z).1 hz
  obtain ⟨k', k2, hLower8⟩ := G_le_units γ k1_2
  rw [e, ← mul_assoc, y2, ← mul_assoc] at f
  have f2 : H.scale2 (q' + -q) ϖ * y * H.scale2 s ϖ = k' := left_inv_eq_right_inv (by
    rw [mul_assoc (H.scale2 _ ϖ), mul_assoc (H.scale2 _ ϖ)]
    exact mul_eq_one_comm.1 f.symm) hLower8
  have := eq_zero_of_pow_mem φ σ (q := q' + -q + s) fun i => by
    have := SecondAuxIndex.G_entries_mem γ'.d.two k2 i i
    rwa [← f2, coweight_conj_apply, upper_diag_eq_one γ theta_mem_projective_cone, one_mul, ← dotProduct_add] at this
  rwa [show q - q' = s by rw [eq_neg_of_add_eq_zero_right this]; abel]
omit φ γ'
theorem mem_of_map_mem (γ : degreeFactor3 H K) {F : Type} [Field F] (ι : K →+* F) (h : g.map ι ∈ G H Λ ⊤) : g ∈ G H Λ ⊤ := by
  have δ := γ.map ι
  have r : IsRegularCoweight H Λ 1 := ones_coweight_regular γ.d.standard_statement
  obtain ⟨u, a, s, ⟨s1, w, s2, ω, mulVec_eq_zero_of_det_ne_zero, hOmegaSpec⟩, u', c, e⟩ := δ.d.bruhat_factorization r r h
  obtain ⟨μ, hμ⟩ := exists_dual_of_addEquiv w.symm 1
  obtain ⟨y, theta_mem_projective_cone, y2⟩ := unipotent_induction (P := fun u => ∃ y ∈ Upper H Λ ⊤ μ, u * s = s * y) ⟨1, one_mem _, by simp⟩ (fun i p q a _ => by
    obtain ⟨i', d, e1, -, e2, hPassSpec⟩ := s2.pass δ.d.toTaggedIndex s1 p q.1
    exact ⟨_, rootElt_mem_upper e2 (by rw [e1, hμ]; exact q.2) trivial, hPassSpec a⟩)
    (fun _ _ ⟨y, p, q⟩ ⟨y', p', q'⟩ => ⟨_, mul_mem p p', by rw [mul_assoc, q', ← mul_assoc, q, mul_assoc]⟩) a
  obtain ⟨v, v1, v', v2, rfl⟩ := exists_opposite_factorization δ.d.toTaggedIndex r theta_mem_projective_cone
  obtain ⟨k, k1_2, w', k2, hLower8⟩ := γ.x.exists_monomial_of_lattice mulVec_eq_zero_of_det_ne_zero
  obtain rfl : w' = w := AddEquiv.ext fun v => (LinearMap.congr_fun hLower8 v).trans (hOmegaSpec v).symm
  obtain ⟨t, t1, rfl⟩ := δ.d.exists_torus_eq_mul_of_same_weyl δ.top.d.two s1 (G_map ι γ.d.two (fun _ _ => trivial) k1_2) s2
    fun i j f => (congrArg ι (k2 i j f)).trans ι.map_zero
  obtain ⟨k', hKMem, hKEq⟩ := G_le_units γ.d.toTaggedIndex k1_2
  obtain ⟨z, hOneLeZ2, hZSpec⟩ := torus_mul_unipotent_eq t1 v1
  rw [← one_mul g, ← hKEq, mul_assoc]
  refine mul_mem k1_2 ?_
  have f : (k' * g).map ι = z * t * (v' * u') := by
    rw [Matrix.map_mul, e, y2, ← hZSpec]
    simp only [← mul_assoc, ← Matrix.map_mul, mul_eq_one_comm.1 hKEq, Matrix.map_one _ ι.map_zero ι.map_one, one_mul]
  have f1 : (k' * g).map ι ∈ G H Λ ⊤ := f ▸ mul_mem (mul_mem (SecondAuxIndex.upper_le_G hOneLeZ2) (SecondAuxIndex.T_le_G t1)) (SecondAuxIndex.upper_le_G (mul_mem v2 c))
  generalize k' * g = g at f f1
  obtain ⟨g', g1, g2⟩ := G_le_units δ.d.toTaggedIndex f1
  have u0 : g * g⁻¹ = 1 := mul_nonsing_inv _ (Ne.isUnit fun z => (isUnit_det_of_right_inverse g2).ne_zero
    ((ι.map_det g).symm.trans (by rw [z, map_zero])))
  obtain rfl : g' = g⁻¹.map ι := left_inv_eq_right_inv (mul_eq_one_comm.1 g2) (by
    rw [← Matrix.map_mul, u0, Matrix.map_one _ ι.map_zero ι.map_one])
  obtain ⟨d, rfl⟩ := exists_diagonal_of_mem_T t1
  obtain ⟨a, a1, a', a2, m, m1, rfl, hASpec⟩ := γ.x.hundred_le_lam (ν := 1) (isHomogeneous_of_map3 ι ι.injective (isHomogeneous_of_mem δ.d.toTaggedIndex f1)) u0
    (fun i j k => (map_eq_zero ι).1 (mem_weightSpace_of_mem f1 i j k)) (fun i j k => (map_eq_zero ι).1 (mem_weightSpace_of_mem g1 i j k)) (Ne.isUnit fun z0 =>
      (δ.d.toTaggedIndex.hCardT hOneLeZ2 (mul_mem v2 c) ((SecondAuxIndex.T_le_units t1).elim fun _ h => IsUnit.of_mul_eq_one _ h.2) fun i j k =>
        diagonal_apply_ne _ fun e => k (by rw [e])).ne_zero (by rw [← f]; exact (lead_map ι g).symm.trans (by rw [z0, map_zero])))
  rw [Matrix.map_mul, Matrix.map_mul] at f
  have := (model_hom_ext_of_projection δ.d (unipotent_map_top ι γ.d.two a1) (isHomogeneous_map ι m1.2) (Matrix.ext fun i j => by
    rw [HasIntegralGrading, mul_diagonal, mul_diagonal, diagonal_mul]
    split_ifs with p q
    · rw [one_mul]
    · rw [map_apply, hASpec i j (by
        rw [p, zero_dotProduct, Int.sign_zero, Ne, Int.sign_eq_zero_iff_zero]
        exact ones_coweight_regular (Λ := ⊤) γ.d.standard_statement i q trivial), map_zero, mul_zero]
    all_goals rw [mul_zero, mul_zero]) (unipotent_map_top ι γ.d.two a2) hOneLeZ2 t1 (mul_mem v2 c) f).2.1
  exact mul_mem (mul_mem (SecondAuxIndex.upper_le_G a1) (SecondAuxIndex.T_le_G (γ.d.tor m1.2 m1.1.exists_right_inv.choose_spec (fun i j k =>
    (map_eq_zero ι).1 ((partitionEntropy this i j).trans (diagonal_mem (Set.mem_singleton _) d i j k))) fun _ => trivial))) (SecondAuxIndex.upper_le_G a2)
theorem evalRight : LatticeModel.FieldEnlargementBound := fun _ _ _ σ => σ.std_properties.imp fun c h => ⟨h.1, fun _ K _ _ _ ι ok _ =>
  mem_of_map_mem ⟨(h.2 c le_rfl K ok.unit').1, (h.2 c le_rfl K ok.unit').2⟩ ι⟩
end PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal
