/- Reading edition
Develops derivation-like maps vanishing on étale extensions and algebraic elements,
root-product polynomials with fixed coefficients, and subrings obtained by inverting one
element with extension of ring homomorphisms.
-/

import P.PureShimura.E.EtaleCoordinateFrameworkStatements
import P.PureShimura.D.DerivationsAndEtaleCriteria
import P.PureShimura.A.ArithmeticPeriodDomainDatum

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie.ExtendCore
open Subring DerivationTools Function TensorProduct
variable {A B Q R S T F ι : Type} [CommRing A] [CommRing B] [CommRing Q] [CommRing R] [CommRing S] [CommRing T] [Field F]

theorem exists_constant_index [Finite ι] (χ : ι → Q →+* ℂ) (z : Q →+* ℂ) (h : ∀ q, ∃ c, z q = χ c q) : ∃ c, ∀ q, z q = χ c q := by
  have := Fintype.ofFinite ι
  obtain ⟨c, -, k⟩ := Submodule.exists_finiteIndex_of_cover (s := Finset.univ)
    (p := fun c => (z.eqLocus (χ c)).toAddSubgroup.toIntSubmodule) (Set.eq_univ_of_forall fun q => by simpa using h q)
  refine ⟨c, fun q => mul_left_cancel₀ (Nat.cast_ne_zero.2 k.1) ?_⟩
  have e : z _ = χ c _ := AddSubgroup.nsmul_index_mem (z.eqLocus (χ c)).toAddSubgroup q
  rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at e; exact e
theorem derivation_eq_zero_of_etale {φ : S →+* R} (h : φ.Etale) {β : R →+* A} {δ : R → A} (d : IsDerivationAlong2 β δ) (z : ∀ s, δ (φ s) = 0) (r : R) : δ r = 0 := by
  obtain ⟨ψ, e⟩ := d.hom
  letI := φ.toAlgebra
  letI := (ψ.comp φ).toAlgebra
  haveI : Algebra.Etale S R := h
  have := Algebra.FormallyUnramified.ext' (R := S) (TrivSqZeroExt.fstHom A A A).toRingHom ⟨2, TrivSqZeroExt.kerIdeal_sq A A⟩
    ⟨ψ, fun _ => rfl⟩ ⟨(TrivSqZeroExt.inlHom A A).comp β, fun s => TrivSqZeroExt.ext (e _).1.symm ((e _).2.trans (z s)).symm⟩ fun x => (e x).1
  exact (e r).2.symm.trans (congrArg (fun f => (f r).snd) this)
def tensor2 {β : R →+* A} {δ : R → A} (d : IsDerivationAlong2 β δ) : Subring R where
  carrier := {r | δ r = 0}
  mul_mem' := fun {a b} (u : _ = _) (w : _ = _) => (d.2 a b).trans (by simp [u, w])
  one_mem' := d.one2
  add_mem' := fun {a b} (u : _ = _) (w : _ = _) => (d.1 a b).trans (by simp [u, w])
  zero_mem' := d.topPath
  neg_mem' := fun {a} (u : _ = _) => by simpa [u, d.topPath] using (d.1 a (-a)).symm
theorem isDerivation_comp {β : R →+* A} {δ : R → A} (d : IsDerivationAlong2 β δ) (φ : S →+* R) : IsDerivationAlong2 (β.comp φ) (δ ∘ φ) :=
  ⟨fun a b => (congrArg δ (map_add φ a b)).trans (d.1 _ _), fun a b => (congrArg δ (map_mul φ a b)).trans (d.2 _ _)⟩
theorem isDerivation_vanishes_algebraic [CharZero F] {β : F →+* A} {δ : F → A} (d : IsDerivationAlong2 β δ) {a : F} (h : IsAlgebraic ℤ a) : δ a = 0 := by
  obtain ⟨P, p0, p1⟩ := exists_poly_aeval_zero_derivative_ne_zero h
  have e := d.apply_aeval_eq_derivative (A := ℤ) (fun z => intCast_mem (tensor2 d) z) a P
  rw [p0, d.topPath] at e
  exact ((IsUnit.mk0 _ p1).map β).mul_right_eq_zero.1 e.symm
theorem isDerivation_of_derivation (d : Derivation ℤ R R) : IsDerivationAlong2 (.id R) d := ⟨map_add d, fun a b => by simp [mul_comm]⟩
theorem isAlgebraic_int2 (c : AlgNumbers) : IsAlgebraic ℤ c := (IsFractionRing.isAlgebraic_iff ℤ ℚ _).2 ((algebraicClosure.isAlgebraic ℚ ℂ).1 c)
theorem isIntegral_of_etale_over_subfield {φ : S →+* R} (h : φ.Etale) (z : R →+* F) (k : Subfield F) (m : ∀ s, z (φ s) ∈ k) (r : R) : IsIntegral k (z r) := by
  letI := φ.toAlgebra
  letI := ((z.comp φ).codRestrict k m).toAlgebra
  letI := (z.comp φ).toAlgebra
  haveI : IsScalarTower S k F := .of_algebraMap_eq fun _ => rfl
  haveI : Algebra.Etale S R := h
  haveI : Module.Finite k (k ⊗[S] R) := Algebra.FormallyUnramified.finite_of_free k _
  simpa using (IsIntegral.of_finite k (1 ⊗ₜ r : k ⊗[S] R)).map
    (Algebra.TensorProduct.lift (Algebra.ofId k F) (⟨z, fun _ => rfl⟩ : R →ₐ[S] F) fun _ _ => .all _ _)
theorem finiteType_of_etale2 {f : A →+* B} (h : f.Etale) : f.FiniteType := .of_finitePresentation (RingHom.Etale.iff_flat_and_formallyUnramified.1 h).2.2
open MvPolynomial in
theorem etale_eval_polynomial_adjoin (pushout_with_derivations_exists : PushoutProperties) [CharZero F] {P : Subring F} (k : Subfield F) {n : ℕ} {t : Fin n → P} (h : IsEtaleCoordinates t) {d : Fin n → Derivation ℤ F F}
    (dt : ∀ i j, d i (t j) = if i = j then 1 else 0) (hKill : ∀ i, ∀ a ∈ k, d i a = 0) :
    (eval₂Hom (inclusion (le_sup_right : k.toSubring ≤ P ⊔ _)) (inclusion le_sup_left ∘ t)).Etale := by
  obtain ⟨U, _, η, η', -, -, e, -, u, -⟩ := pushout_with_derivations_exists _ _ _ (MvPolynomial.map (Int.castRingHom k.toSubring)) (eval₂Hom (Int.castRingHom P) t)
  set f := eval₂Hom (inclusion (le_sup_right : k.toSubring ≤ P ⊔ _)) (inclusion le_sup_left ∘ t)
  obtain ⟨ζ, a, b⟩ := u _ f (inclusion le_sup_left) (ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [f])
  have s : Surjective ζ := fun ⟨x, m⟩ => by
    have : P ⊔ k.toSubring ≤ ζ.range.map (P ⊔ k.toSubring).subtype := sup_le (fun y w => ⟨_, ⟨_, RingHom.congr_fun b ⟨y, w⟩⟩, rfl⟩)
      fun y w => ⟨_, ⟨_, RingHom.congr_fun a (C ⟨y, w⟩)⟩, by simp [f]⟩
    obtain ⟨_, ⟨y, rfl⟩, w⟩ := this m
    exact ⟨y, Subtype.ext w⟩
  have i : AlgebraicIndependent k fun j => (t j).1 := algebraicIndependent_of_no_relations (fun b => d b) (fun b => map_zero _) fun b p =>
    (isDerivation_of_derivation (d b)).modularAction (A := k) (b := b) (fun a => hKill b a a.2) (fun j => (t j).1) (fun j => by simp [dt, Pi.single_apply, apply_ite, eq_comm]) p
  letI := f.toAlgebra
  haveI : IsNoetherianRing (MvPolynomial (Fin n) k.toSubring) := inferInstanceAs (IsNoetherianRing (MvPolynomial (Fin n) k))
  haveI : Algebra.FinitePresentation _ _ := RingHom.FinitePresentation.of_finiteType.1 (a ▸ (finiteType_of_etale2 (e h)).comp_surjective s : f.FiniteType)
  haveI : Algebra.FormallyUnramified _ _ := (a ▸ (RingHom.Etale.iff_flat_and_formallyUnramified.1 (e h)).2.1.comp (.of_surjective s) :
    f.FormallyUnramified)
  haveI : FaithfulSMul (MvPolynomial (Fin n) k.toSubring) ↥(P ⊔ k.toSubring) := (faithfulSMul_iff_algebraMap_injective _ _).2 (.of_comp
    (f := (P ⊔ k.toSubring).subtype) (by
      have : (P ⊔ k.toSubring).subtype.comp f = (aeval (R := k) fun j => (t j).1).toRingHom := ringHom_ext (by simp [f]; intros; rfl) (by simp [f])
      exact (congrArg (fun g : _ →+* F => Injective g) this).mpr i))
  haveI : IsIntegrallyClosed (MvPolynomial (Fin n) k.toSubring) := inferInstanceAs (IsIntegrallyClosed (MvPolynomial (Fin n) k))
  exact etale_of_formallyUnramified
theorem null {k : Type} [Field k] {f : k →+* Q} (h : f.FiniteType) (e : k →+* ℂ) {I : Ideal Q} (n : I ≠ ⊤) :
    ∃ z : Q →+* ℂ, z.comp f = e ∧ ∀ a ∈ I, z a = 0 := by
  obtain ⟨J, m, l⟩ := I.exists_le_maximal n
  letI := Ideal.Quotient.field J
  letI := ((Ideal.Quotient.mk J).comp f).toAlgebra
  letI := e.toAlgebra
  haveI : Algebra.FiniteType k (Q ⧸ J) := h.comp_surjective Ideal.Quotient.mk_surjective
  haveI := finite_of_finite_type_of_isJacobsonRing k (Q ⧸ J)
  let g : (Q ⧸ J) →ₐ[k] ℂ := IsAlgClosed.lift
  exact ⟨g.toRingHom.comp (Ideal.Quotient.mk J), RingHom.ext g.commutes, fun a u => (congrArg g (Ideal.Quotient.eq_zero_iff_mem.2 (l u))).trans
    (map_zero g)⟩

section
open Polynomial
variable [Fintype ι]
def productPolynomial (a : ι → R) : R[X] := ∏ b, (X - C (a b))
theorem rootProduct_map (f : R →+* S) (a : ι → R) : (productPolynomial a).map f = productPolynomial (f ∘ a) := by simp [productPolynomial, Polynomial.map_prod]
theorem liftToGenericFiber_coeff_mem {L : Subring R} {a : ι → R} (h : ∀ b, a b ∈ L) (n : ℕ) : (productPolynomial a).coeff n ∈ L := by
  rw [show productPolynomial a = _ from (rootProduct_map L.subtype fun b => ⟨a b, h b⟩).symm, coeff_map]; exact Subtype.prop _
theorem rootProduct_coeff_fixed {f : R →+* R} {a : ι → R} {φ : ι → ι} (i : Injective φ) (h : ∀ b, f (a b) = a (φ b)) (n : ℕ) :
    f ((productPolynomial a).coeff n) = (productPolynomial a).coeff n := by
  rw [← coeff_map, rootProduct_map, show f ∘ a = a ∘ φ from funext h]
  exact congrArg (coeff · n) ((Finite.injective_iff_bijective.1 i).prod_comp fun b => X - C (a b))
variable {P : Subring F} {μ : P →+* Q} {pr : ι → Q →+* F} (e : ∀ b, (pr b).comp μ = P.subtype) (i : ∀ q, (∀ b, pr b q = 0) → q = 0)
  (c : ∀ q n, (productPolynomial (pr · q)).coeff n ∈ P)
include i in
theorem exists_scalar_mul_integral_poly (I : Ideal Q) (h : I.IsPrime) : ∃ b, ∀ q, pr b q = 0 → q ∈ I :=
  let ⟨b, _, u⟩ := (h.inf_le' (s := Finset.univ) (f := fun b => RingHom.ker (pr b))).1 fun q m =>
    (i q fun b => Finset.inf_le (f := fun b => RingHom.ker (pr b)) (Finset.mem_univ b) m) ▸ zero_mem I
  ⟨b, u⟩
include e i c
theorem exists_monic_charpoly (q : Q) : ∃ f : P[X], (f.Monic ∧ f.natDegree ≤ Fintype.card ι ∧ f.eval₂ μ q = 0) ∧ f.map P.subtype = productPolynomial (pr · q) := by
  obtain ⟨f, a, b, m⟩ := lifts_and_natDegree_eq_and_monic (f := P.subtype) ((lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, c q n⟩, rfl⟩)
    (monic_prod_X_sub_C (pr · q) Finset.univ)
  refine ⟨f, ⟨m, b.le.trans (natDegree_finset_prod_X_sub_C_eq_card _ _).le, i _ fun b => ?_⟩, a⟩
  rw [hom_eval₂, e, eval₂_eq_eval_map, a, productPolynomial, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp)
theorem exists_root_of_pow_eq {L : Subring F} (l : P ≤ L) (m : ∀ b q, pr b q ∈ L) (ev : L →+* ℂ) (z : Q →+* ℂ) (h : z.comp μ = ev.comp (inclusion l)) :
    ∃ b, ∀ q, z q = ev ⟨_, m b q⟩ := exists_constant_index (fun b => ev.comp ((pr b).codRestrict L (m b))) z fun q => by
  obtain ⟨f, ⟨-, -, a⟩, b⟩ := exists_monic_charpoly e i c q
  have k : f.map (inclusion l) = productPolynomial fun b => ⟨_, m b q⟩ := map_injective L.subtype L.subtype_injective (by rw [Polynomial.map_map, rootProduct_map]; exact b)
  have := congrArg z a
  rw [hom_eval₂, h, ← eval₂_map, k, eval₂_eq_eval_map, rootProduct_map, map_zero, productPolynomial, eval_prod, Finset.prod_eq_zero_iff] at this
  exact this.imp fun b u => (by simpa [sub_eq_zero] using u.2 : z q = ev ⟨_, m b q⟩)
end

def galoisMap (σ : ℂ ≃+* ℂ) : AlgNumbers →+* AlgNumbers := (σ.toRingHom.comp (algebraMap AlgNumbers ℂ)).codRestrict AlgNumbers fun c =>
  mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 c.2).algHom σ.toRingHom.toRatAlgHom)
theorem left_common_of_level_four_rigidity [Algebra AlgNumbers F] {P : Subring F} {G : (ℂ ≃+* ℂ) → Prop} (g1 : G (.refl ℂ)) (hgZero2 : ∀ σ τ, G σ → G τ → G (σ.trans τ)) {O : Subring ℂ}
    (o : ∀ c, (∀ σ, G σ → σ c = c) → c ∈ O) {a : F} (m : a ∈ P ⊔ constantLift F ⊤) (h : ∀ σ, G σ → ∃ Ψ : F →+* F, (∀ s ∈ P, Ψ s = s) ∧
      (∀ c, Ψ (algebraMap AlgNumbers F c) = algebraMap AlgNumbers F (galoisMap σ c)) ∧ Ψ a = a) : a ∈ P ⊔ constantLift F O := by
  have m' : a ∈ (Algebra.adjoin P ((MonoidHom.mrange (algebraMap AlgNumbers F) : Submonoid F) : Set F)).toSubmodule :=
    (sup_le (fun s u => Subalgebra.algebraMap_mem _ (⟨s, u⟩ : P)) (fun _ ⟨c, _, e⟩ => Algebra.subset_adjoin ⟨c, e⟩) :
      P ⊔ constantLift F ⊤ ≤ (Algebra.adjoin P ((MonoidHom.mrange (algebraMap AlgNumbers F) : Submonoid F) : Set F)).toSubring) m
  rw [Algebra.adjoin_eq_span, Submonoid.closure_eq] at m'
  obtain ⟨n, f, g, e⟩ := Submodule.mem_span_set'.1 m'
  choose c hc using fun i => (g i).2
  let U : Set (Fin n → AlgNumbers) := {x | ∃ σ, G σ ∧ galoisMap σ ∘ c = x}
  have fin : U.Finite := (Set.Finite.pi' fun i => (minpoly ℚ (c i)).rootSet_finite AlgNumbers).subset (by
    rintro _ ⟨σ, -, rfl⟩ i
    exact Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero ((algebraicClosure.isAlgebraic ℚ ℂ).1 _).isIntegral,
      (Polynomial.aeval_algHom_apply (galoisMap σ).toRatAlgHom _ _).trans (by simp)⟩)
  have := fin.fintype
  have : Nonempty U := ⟨⟨_, _, g1, rfl⟩⟩
  have k : ∀ x : U, a = ∑ i, (f i).1 * algebraMap AlgNumbers F (x.1 i) := by
    rintro ⟨_, σ, u, rfl⟩
    obtain ⟨Ψ, p1, p2, hPsiEq⟩ := h σ u
    rw [← hPsiEq, ← e, map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_mul Ψ _ _).trans (by rw [p1 _ (f i).2, ← hc, p2]; rfl)
  have k' : a = ∑ i, (f i).1 * algebraMap AlgNumbers F ((∑ x : U, x.1 i) / Fintype.card U) := by
    have : CharZero F := (algebraMap AlgNumbers F).charZero_iff (algebraMap AlgNumbers F).injective |>.1 inferInstance
    simp only [map_div₀, map_sum, map_natCast, ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
    rw [Finset.sum_comm, ← Finset.sum_congr rfl fun x _ => k x, Finset.sum_const, nsmul_eq_mul]
    exact (mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).symm
  refine k' ▸ sum_mem fun i _ => mul_mem (le_sup_left (a := P) (f i).2) (le_sup_right (a := P) ⟨_, o _ fun σ u => ?_, rfl⟩)
  refine congrArg Subtype.val (show galoisMap σ ((∑ x : U, x.1 i) / Fintype.card U) = (∑ x : U, x.1 i) / Fintype.card U from ?_)
  rw [map_div₀, map_natCast, map_sum]
  exact congrArg (· / _) (((Finite.injective_iff_bijective (f := fun x : U => (⟨galoisMap σ ∘ x.1, let ⟨τ, w, e⟩ := x.2
    ⟨_, hgZero2 τ σ w u, e ▸ rfl⟩⟩ : U))).1 fun x y e => Subtype.ext ((galoisMap σ).injective.comp_left (congrArg Subtype.val e))).sum_comp fun x => x.1 i)
theorem eq_zero_of_dvd_all_pow {p : ℕ} (h : IsHausdorff (Ideal.span {(p : A)}) A) {a : A} (d : ∀ k, (p : A) ^ k ∣ a) : a = 0 := h.haus a fun k => by
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton.2 (d k)
theorem exists_int_pow_approx {p : ℕ} (n : p ≠ 0) {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ} (h : ∀ a ∈ K, a ∈ V → ∃ z : ℤ, (a - z) / p ∈ V)
    {a : ℂ} (m : a ∈ K) (m' : a ∈ V) (k : ℕ) : ∃ z : ℤ, (a - z) / p ^ k ∈ V := by
  induction k with
  | zero => exact ⟨0, by simpa⟩
  | succ k ih =>
    obtain ⟨z, u⟩ := ih
    obtain ⟨z', w⟩ := h _ (div_mem (sub_mem m (intCast_mem K z)) (pow_mem (natCast_mem K p) k)) u
    refine ⟨z + p ^ k * z', ?_⟩
    convert w using 1
    push_cast; field_simp; ring
theorem map_inv_of_isUnit {n : ℕ} (f : A →+* B) {g : SquareMatrix n A} (u : IsUnit g) : g⁻¹.map f = (g.map f)⁻¹ := (Matrix.inv_eq_left_inv (by
  rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 u), Matrix.map_one _ (map_zero f) (map_one f)])).symm
section
variable {L : Subring T} {h : T} (m : h ∈ L)
def saturationSubring : Subring T where
  carrier := {a | ∃ n : ℕ, h ^ n * a ∈ L}
  mul_mem' := fun ⟨n, u⟩ ⟨k, w⟩ => ⟨n + k, by convert mul_mem u w using 1; ring⟩
  one_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨n, u⟩ ⟨k, w⟩ => ⟨n + k, by convert add_mem (mul_mem u (pow_mem m k)) (mul_mem w (pow_mem m n)) using 1; ring⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨n, u⟩ => ⟨n, by simpa using neg_mem u⟩
theorem le_localizedSubring : L ≤ saturationSubring m := fun a u => ⟨0, by simpa using u⟩
theorem exists_extend_localized (u : IsUnit h) (μ : L →+* R) (w : IsUnit (μ ⟨h, m⟩)) : ∃ ν : saturationSubring m →+* R, ν.comp (inclusion (le_localizedSubring m)) = μ := by
  letI := (inclusion (le_localizedSubring m)).toAlgebra
  obtain ⟨g, e⟩ := u.exists_right_inv
  haveI : IsLocalization.Away (⟨h, m⟩ : L) (saturationSubring m) := .mk _ (.of_mul_eq_one ⟨g, 1, by simp [e]⟩ (Subtype.ext e))
    (fun ⟨a, n, k⟩ => ⟨n, ⟨_, k⟩, Subtype.ext (mul_comm _ _)⟩) fun a b k => ⟨0, congrArg _ (Subtype.ext (congrArg (·.1) k))⟩
  exact ⟨_, IsLocalization.Away.lift_comp _ w⟩
end
theorem exists_common_power_clearing [Finite ι] {L : Subring T} {h a : ι → T} (m : ∀ b, h b ∈ L) (u : ∀ b, a b ∈ saturationSubring (m b)) : ∃ n : ℕ, ∀ b, h b ^ n * a b ∈ L := by
  choose n k using u
  obtain ⟨N, l⟩ := Finite.exists_le n
  exact ⟨N, fun b => by rw [← Nat.sub_add_cancel (l b), pow_add, mul_assoc]; exact mul_mem (pow_mem (m b) _) (k b)⟩

end PureShimura2.extendLie.ExtendCore
