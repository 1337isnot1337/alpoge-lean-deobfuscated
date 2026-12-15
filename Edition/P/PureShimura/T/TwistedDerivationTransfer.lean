/- Reading edition
Shows a derivation corrected by a linear combination of pulled-back derivations remains
derivation-like, and that homogeneous self-map conditions descend from jointly injective
projections to the source ring.
-/

import P.PureShimura.D.DerivationsEtaleRootProducts
import P.PureShimura.D.DerivationsOfMatricesAndFrameTransport

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie.ExtendCore
open Matrix DerivationTools Function matrixSubring2 matrixSubring2.P PureShimura2.L
open normProduct (GradedPairingData isWeightTriangular isScaledLieCompatible)
variable {A A' B Q R S T ι : Type} [CommRing A] [CommRing A'] [CommRing B] [CommRing Q] [CommRing R] [CommRing S] [CommRing T] {n N : ℕ}

theorem exists_derivation_localization_away (d : Derivation ℤ A A) (x : A) [Algebra A R] [IsLocalization.Away x R] :
    ∃ d' : Derivation ℤ R R, ∀ a, d' (algebraMap A R a) = algebraMap A R (d a) := by
  obtain ⟨ψ, e⟩ := IsDerivationAlong2.hom (i := algebraMap A R) (δ := fun a => algebraMap A R (d a)) ⟨by simp, by simp [mul_comm]⟩
  have u : IsUnit (ψ x) := TrivSqZeroExt.isUnit_iff_isUnit_fst.2 ((e x).1 ▸ IsLocalization.Away.algebraMap_isUnit x)
  let θ : R →+* _ := IsLocalization.Away.lift x u
  have a : ∀ r, (θ r).fst = r := RingHom.congr_fun (IsLocalization.ringHom_ext (.powers x)
    (j := (TrivSqZeroExt.fstHom R R R).toRingHom.comp θ) (k := .id R) (RingHom.ext fun a => by simp [θ, e]))
  exact ⟨.mk' ((TrivSqZeroExt.sndHom R R).toAddMonoidHom.comp θ.toAddMonoidHom).toIntLinearMap fun x y => by simp [a, mul_comm],
    fun r => (congrArg (·.snd) (IsLocalization.Away.lift_eq x u r)).trans (e r).2⟩
theorem eq_of_isAlgebraic_of_eval_eq [IsDomain A] [Algebra ℂ A] {ε : A →+* ℂ} (e : ∀ c, ε (algebraMap ℂ A c) = c) {φ ψ : S →+* A} {x : S} (h : IsAlgebraic ℤ x)
    (k : ε (φ x) = ε (ψ x)) : φ x = ψ x := by
  have r : ∀ a : A, IsAlgebraic ℤ a → a ∈ (algebraMap ℂ A).range := fun a h => minpoly.mem_range_of_degree_eq_one ℂ a
    (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible (h.extendScalars (S := ℂ) Int.cast_injective).isIntegral))
  obtain ⟨a, u : _ = φ x⟩ := r _ (h.algHom φ.toIntAlgHom)
  obtain ⟨b, w : _ = ψ x⟩ := r _ (h.algHom ψ.toIntAlgHom)
  rw [← u, ← w, e, e] at k; rw [← u, ← w, k]
theorem exists_sum_smul_map_of_sup_range {η : Q →+* T} {η' : R →+* T} (h : η.range ⊔ η'.range = ⊤) (m : SquareMatrix n T) :
    ∃ (k : ℕ) (u : Fin k → Q) (w : Fin k → SquareMatrix n R), m = ∑ i, η (u i) • (w i).map η' := by
  letI := η.toAlgebra
  have s : ∀ x : T, x ∈ Submodule.span Q (Set.range η') := fun x => by
    have : x ∈ (Algebra.adjoin Q ((MonoidHom.mrange η' : Submonoid T) : Set T)).toSubmodule := (sup_le (fun _ ⟨s, u⟩ => u ▸
      Subalgebra.algebraMap_mem _ s) (fun _ u => Algebra.subset_adjoin u) : η.range ⊔ η'.range ≤
        (Algebra.adjoin Q ((MonoidHom.mrange η' : Submonoid T) : Set T)).toSubring) (h.ge trivial)
    rwa [Algebra.adjoin_eq_span, Submonoid.closure_eq] at this
  have : m ∈ Submodule.span Q (Set.range fun w : SquareMatrix n R => w.map η') := matrix_eq_sum_single m ▸ sum_mem fun a _ => sum_mem fun b _ =>
    (Submodule.span_le (p := (Submodule.span Q (Set.range fun w : SquareMatrix n R => w.map η')).comap (singleLinearMap Q a b))).2
      (Set.range_subset_iff.2 fun r => Submodule.subset_span ⟨single a b r, map_single _ _ _ _⟩) (s (m a b))
  obtain ⟨k, u, g, e⟩ := Submodule.mem_span_set'.1 this
  choose w hw using fun i => (g i).2
  exact ⟨k, u, w, e ▸ Finset.sum_congr rfl fun i _ => hw i ▸ rfl⟩
theorem isDerivation_twisted_difference (d' : Derivation ℤ R R) (ξ : B →+* R) (φ : S →+* B) (c : Fin n → R) (d : Fin n → Derivation ℤ B B) :
    IsDerivationAlong2 (ξ.comp φ) fun r => d' (ξ (φ r)) - ∑ j, c j * ξ (d j (φ r)) :=
  ⟨fun a b => by simp [mul_add, Finset.sum_add_distrib]; ring,
    fun a b => by simp [mul_add, Finset.sum_add_distrib, mul_sub, sub_mul, Finset.mul_sum, mul_comm, mul_left_comm]; ring⟩
theorem chain_of_normal {t : Fin n → S} (h : IsEtaleCoordinates t) {β : S →+* R} {δ : S → R} (d : IsDerivationAlong2 β δ) (z : ∀ j, δ (t j) = 0) : ∀ r, δ r = 0 :=
  derivation_eq_zero_of_etale h d fun _ => MvPolynomial.eval₂_mem (s := tensor2 d) (fun _ _ => intCast_mem _ _) z
variable {s : GradedPairingData}
theorem map20 (h : UniformResiduesBelowDepth s B) (β : B →+* R) : UniformResiduesBelowDepth s R := ⟨map_ofNat β 2 ▸ h.1.map β, by
  convert h.2.map β using 1
  exact (congrArg det (Matrix.ext fun _ _ => (map_intCast β _).symm)).trans (β.map_det _).symm⟩
variable {P : isChartPlace A s.N n} {φ : A →+* B} {g : SquareMatrix s.N B}
theorem map21 (h : IsCompatibleGauge P φ g) (β : B →+* R) : IsCompatibleGauge P (β.comp φ) (g.map β) := by
  refine ⟨h.1.map β.mapMatrix, fun x => (intertwining_map_ringHom (c' := fun i => (s.L.c i).map Int.cast) h.2.1 β x).trans
    (congrArg (fun c => continuous_ad c _ * _) (funext fun i => Matrix.ext fun _ _ => map_intCast β _)), ?_⟩
  have := congrArg (·.map β) h.2.2
  simp only [Matrix.map_mul, isChartPlace.ad, structureCombination_map, grading_map] at this
  exact this
theorem natSmulCancels_sum_partials (e : IsEtaleCoordinates (φ ∘ P.t)) {ι : B →+* S} {d : Fin n → Derivation ℤ S S} {a : Fin n → Vec2 s.N S} {t : Fin n → S}
    (h : ∀ b, t b = ι (φ (P.t b)) ∧ natSmulCancels P (ι.comp φ) (g.map ι) (d b) (a b)) (dt : ∀ i j, d i (t j) = if i = j then 1 else 0)
    (ξ : S →+* R) (d' : Derivation ℤ R R) : natSmulCancels P ((ξ.comp ι).comp φ) (g.map (ξ.comp ι)) d' (∑ j, d' (ξ (t j)) • fun r => ξ (a j r)) := by
  obtain rfl : t = _ := funext fun b => (h b).1
  have c := fun r => sub_eq_zero.1 (chain_of_normal e (isDerivation_twisted_difference d' ξ ι (fun j => d' (ξ (ι (φ (P.t j))))) d) (fun j => by simp [dt, apply_ite ξ]) r)
  refine ⟨fun r => (c _).trans (Finset.sum_congr rfl fun j _ => congrArg (_ * ξ ·) (((h j).2.1 r).trans (by simp [dt]))), ?_⟩
  have k : ∀ j, ((g.map ι).map (d j)).map ξ + g.map (ξ.comp ι) * (P.Γ j).map ((ξ.comp ι).comp φ) =
      ad s.L R (fun r => ξ (a j r)) * g.map (ξ.comp ι) := fun j => by
    have := congrArg (·.map ξ) (h j).2.2
    simp only [isChartPlace.localPairing, RingHom.comp_apply, dt, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Matrix.map_add _ (map_add ξ), Matrix.map_mul, ad_map_ringHom] at this
    exact this
  simp only [ad_sum, ad_smul, Finset.sum_mul, smul_mul_assoc, ← k, smul_add, Finset.sum_add_distrib, isChartPlace.localPairing, Finset.mul_sum, mul_smul_comm]
  exact congrArg (· + _) (Matrix.ext fun a b => (c _).trans (by simp [Matrix.sum_apply]))
theorem homogeneousSelfMap_of_projections {P : isChartPlace A N n} {P' : isChartPlace A' N n} {φ' : A' →+* B} {D : Fin n → Derivation ℤ B B} {c : SquareMatrix N B} (pr : ι → B →+* R)
    (i : ∀ a b, (∀ k, pr k a = pr k b) → a = b) {d : Fin n → Derivation ℤ R R} (e : ∀ k j a, pr k (D j a) = d j (pr k a)) (u : IsUnit c)
    (h : ∀ k, P.IsTransition ((pr k).comp φ) P' ((pr k).comp φ') d (c.map (pr k))) : P.IsTransition φ P' φ' D c := by
  have i' : ∀ {m m'} (a b : Matrix (Fin m) (Fin m') B), (∀ k, a.map (pr k) = b.map (pr k)) → a = b := fun a b h =>
    Matrix.ext fun x y => i _ _ fun k => congrFun₂ (h k) x y
  refine ⟨fun j => ⟨fun a => i _ _ fun k => (e k j _).trans (((h k).ext j).1 a), fun a => i _ _ fun k => (e k j _).trans
    ((((h k).ext j).2 a).trans (by simp [e]))⟩, ⟨u, fun x => i' _ _ fun k => ?_⟩, funext fun x => i _ _ fun k => ?_,
    fun j => i' _ _ fun k => ?_, i' _ _ fun k => ?_⟩
  · simp only [Matrix.map_mul, isChartPlace.ad, structureCombination_map, comp_mulVec4]; exact (h k).lie.2 _
  · have r : pr k ∘ (c *ᵥ (φ ∘ P.h) - φ' ∘ P'.h) = c.map (pr k) *ᵥ ((pr k).comp φ ∘ P.h) - (pr k).comp φ' ∘ P'.h :=
      funext fun y => (map_sub _ _ _).trans (congrArg (· - _) (congrFun (comp_mulVec4 (pr k) c _) y))
    refine congrFun (((comp_mulVec4 (pr k) _ _).trans ?_).trans r.symm) x
    rw [r, isChartPlace.ad, structureCombination_map]; exact (h k).projection_relation
  · rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, show (c.map (D j)).map (pr k) = _ from Matrix.ext fun _ _ => e k j _]
    exact ((h k).flat j).trans (congrArg (· * _) (Matrix.ext fun _ _ => by simp [isChartPlace.localPairing, Matrix.sum_apply, e]))
  · rw [Matrix.map_mul, Matrix.map_mul]
    exact (h k).jac.trans (congrArg (· * _) (Matrix.ext fun _ _ => (e k _ _).symm))
theorem transfer_of_map_eq_smul {f : A →+* R} (i : Injective f) {c : SquareMatrix s.N A} {m : SquareMatrix s.N R} {k : A} (e : c.map f = f k • m) : (isWeightTriangular m → isWeightTriangular c) ∧
    (isScaledLieCompatible s 1 m → isScaledLieCompatible s k c) ∧ ∀ (d : Derivation ℤ A A) (d' : Derivation ℤ R R) a a', (∀ a, d' (f a) = f (d a)) → d k = 0 →
      m.map d' + m * ad s.L R (f ∘ a) = ad s.L R (f ∘ a') * m → c.map d + c * ad s.L A a = ad s.L A a' * c := by
  refine ⟨fun h a b l => i ((congrFun₂ e a b).trans (by simp [h a b l])), fun h x => Matrix.map_injective i ?_,
    fun d d' a a' r z h => Matrix.map_injective i ?_⟩
  · have := h (f ∘ x)
    simp only [Matrix.map_smul' _ _ _ (map_mul f), Matrix.map_mul, ad_map_ringHom, comp_mulVec4, e, smul_mulVec, ad_smul, smul_mul_assoc, mul_smul_comm,
      ← this, one_smul]
  have : (c.map d).map f = f k • m.map d' := Matrix.ext fun a b => (r _).symm.trans ((congrArg d' (congrFun₂ e a b)).trans (by simp [r, z]))
  simp only [Matrix.map_add _ (map_add f), Matrix.map_mul, ad_map_ringHom, this, e, smul_mul_assoc, mul_smul_comm, ← h, smul_add]

end PureShimura2.extendLie.ExtendCore
