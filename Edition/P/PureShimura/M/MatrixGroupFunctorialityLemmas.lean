/- Reading edition
Collects functoriality of weight-graded matrix groups, showing lattice automorphisms, gate
inputs, upper bounds, uniformizations, and graded families are preserved by ring maps,
enlarging lattices, and pullback along covers.
-/

import P.PureShimura.A.AdicTransportBasicLemmas
import P.PureShimura.F.ForwardStepConstructionAxioms
import P.PureShimura.C.ChevalleySubgroupsAndBasicRelations

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Y
open Matrix TriBits Witness MvPowerSeries
open Transfer4 (WeightedLieData)
variable {n l m m' p N : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ Λ' : FiniteGrowthAlgebra.AuxVar2 l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {a : LocalAlgebraicChart n m R} {a' : LocalAlgebraicChart n m' R'} {I : Ideal A} {π : A} {x x' x'' : R →+* A} {Y Y' g k k' G G' Γ : SquareMatrix n A}
  {φ : A →+* A} {ψ : B →+* B} {S : Subring A}
theorem map_mem_G (h2 : IsUnit (2 : A)) (τ : A →+* B) {S' : Subring B} (hA : ∀ a ∈ S, τ a ∈ S') (le : Λ ≤ Λ') (h : g ∈ FiniteGrowthAlgebra.G H Λ S) :
    g.map τ ∈ FiniteGrowthAlgebra.G H Λ' S' :=
  (sup_le (FiniteGrowthAlgebra.add_bound_le_pow fun ν u a b => Submonoid.mem_comap.2 ((FiniteGrowthAlgebra.mapMatrix_tensorPow τ ν u).symm ▸ FiniteGrowthAlgebra.T_le_G (FiniteGrowthAlgebra.torusElt_mem_T ν (hA _ a) (hA _ b))))
    (FiniteGrowthAlgebra.unipotentSubmonoid_le fun i a b x c => Submonoid.mem_comap.2 ((FiniteGrowthAlgebra.mapMatrix_root τ h2 i x).symm ▸ FiniteGrowthAlgebra.rootElt_mem_G a (le b) (hA _ c))) :
    FiniteGrowthAlgebra.T H S ⊔ FiniteGrowthAlgebra.U H S Λ ≤ (FiniteGrowthAlgebra.G H Λ' S').comap (τ.mapMatrix : SquareMatrix n A →+* SquareMatrix n B)) h
theorem sub_family_of_mem_group (h : g ∈ FiniteGrowthAlgebra.G H Λ S) : SubFamily H Λ g := by
  have one : SubFamily H Λ (1 : SquareMatrix n A) := diagonal_weightSupported Λ.zero_mem _
  let M : Submonoid (SquareMatrix n A) := ⟨⟨{g | SubFamily H Λ g}, fun a b => SubFamily.mul a b fun _ s _ t => Λ.add_mem s t⟩, one⟩
  refine (sup_le (FiniteGrowthAlgebra.add_bound_le_pow fun ν u _ _ => diagonal_weightSupported Λ.zero_mem _) (FiniteGrowthAlgebra.unipotentSubmonoid_le fun i _ b x _ => ?_) : _ ≤ M) h
  have s : SubFamily H Λ (ad H.L A (Pi.single i 1)) := IsIrreducibleClosed.ad fun j e => by
    by_cases c : j = i
    · exact c ▸ b
    · exact (e (Pi.single_eq_of_ne c _)).elim
  exact (one.add (s.smul _)).add (SubFamily.smul (M.pow_mem s 2) _)
theorem lattice_automorphism_top (h : isLatticeAutomorphism H Λ g) : isLatticeAutomorphism H ⊤ g := ⟨h.1, fun _ _ _ => trivial⟩
theorem finiteness_consequence_of_top (h : HasIndexFactorization p H μ Λ G) : HasIndexFactorization p H μ ⊤ G := let ⟨g, a, b⟩ := h; ⟨g, lattice_automorphism_top a, b⟩
theorem upper_top (h : Upper p H Λ N Γ) : Upper p H ⊤ N Γ := ⟨h.1, h.2.1, fun _ _ _ => trivial⟩
theorem mul_inv3 (h : isLatticeAutomorphism H Λ g) : g * g⁻¹ = 1 := mul_nonsing_inv _ (bounded_det2 h)
theorem inv_mul4 (h : isLatticeAutomorphism H Λ g) : g⁻¹ * g = 1 := nonsing_inv_mul _ (bounded_det2 h)
theorem mul_supported (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) (g : SquareMatrix n A) : (g.map τ).map ψ = (g.map φ).map τ :=
  Matrix.ext fun i j => RingHom.congr_fun e (g i j)
theorem map14 (h : Intertwining2 φ G G' k) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) : Intertwining2 ψ (G.map τ) (G'.map τ) (k.map τ) := by
  rw [Intertwining2, mul_supported τ e, ← Matrix.map_mul, ← Matrix.map_mul, h]
theorem gate_input_map (h : HasIndexFactorization p H μ Λ G) (τ : A →+* B) : HasIndexFactorization p H μ Λ (G.map τ) :=
  let ⟨_, a, b⟩ := h; ⟨_, map_ringHom2 a τ, by rw [b, Matrix.map_mul, pScaling_map]⟩
theorem map_smul_matrix2 (τ : A →+* B) (c : A) (g : SquareMatrix n A) : (c • g).map τ = τ c • g.map τ := Matrix.ext fun _ _ => map_mul τ _ _
theorem map_one3 (τ : A →+* B) : (1 : SquareMatrix n A).map τ = 1 := map_one τ.mapMatrix
theorem upper_map (h : Upper p H Λ N Γ) (τ : A →+* B) : Upper p H Λ N (Γ.map τ) :=
  ⟨fun v => by simpa using map_smul_mul_ad_eq τ h.1 v, let ⟨_, e⟩ := h.2.1; ⟨_, by rw [← Matrix.map_mul, e, map_smul_matrix2, map_one3, map_pow, map_natCast]⟩,
    SubFamily.map (H := H) (S := Λ) h.2.2 τ⟩
theorem det_regular_of_upper (r : IsRegular (p : A)) (h : Upper p H Λ N Γ) : IsRegular Γ.det := by
  obtain ⟨Γ', e⟩ := h.2.1
  have := congrArg det e
  rw [det_mul, det_smul, det_one, mul_one] at this
  exact (isRegular_mul_iff.1 (this ▸ (r.pow _).pow _)).1
theorem uniformization_map2 (h : IsLiftCompatible p H a φ x G) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) : IsLiftCompatible p H a ψ (τ.comp x) (G.map τ) := by
  obtain ⟨Y, t, rfl⟩ := h
  exact ⟨_, by rw [← RingHom.comp_assoc x τ ψ, e]; exact map24 τ t (map_span_p_le τ), Matrix.map_mul⟩
theorem graded_family_map (h : StructuralData p H μ Λ a φ G x k) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) : StructuralData p H μ Λ a ψ (G.map τ) (τ.comp x) (k.map τ) :=
  let ⟨a, b, _, c, d⟩ := h; ⟨map_ringHom2 a τ, isWeightTriangular_map b τ, _, uniformization_map2 c τ e, map14 d τ e⟩
theorem pow_comp_of_semiconj {τ : A →+* B} (e : ψ.comp τ = τ.comp φ) (N : ℕ) : (ψ ^ N : B →+* B).comp τ = τ.comp (φ ^ N : A →+* A) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [pow_succ, pow_succ, RingHom.mul_def, RingHom.mul_def, RingHom.comp_assoc, e, ← RingHom.comp_assoc, ih]; rfl
theorem map_frobTwist {τ : A →+* B} (e : ψ.comp τ = τ.comp φ) : (frobTwist φ G Γ N).map τ = frobTwist ψ (G.map τ) (Γ.map τ) N := by
  have : ∀ N, (iterate_shifted_ack_le φ G N).map τ = iterate_shifted_ack_le ψ (G.map τ) N := fun N => by
    induction N with
    | zero => exact map_one3 τ
    | succ N ih => rw [iterate_shifted_ack_le, iterate_shifted_ack_le, Matrix.map_mul, ← ih, mul_supported τ e]
  rw [frobTwist, frobTwist, Matrix.map_mul, this, mul_supported τ (pow_comp_of_semiconj e N)]
theorem comp7 {J : Ideal B} (τ : A →+* B) (h : AsympMonotone (Ideal.span {π}) x x') (e : τ π ∈ J) : AsympMonotone J (τ.comp x) (τ.comp x') := fun f => by
  obtain ⟨c, u⟩ := Ideal.mem_span_singleton'.1 (h f)
  rw [RingHom.comp_apply, RingHom.comp_apply, ← map_sub, ← u, map_mul]
  exact J.mul_mem_left _ e
theorem permutationTags (hOrderAux : PowerSeriesLiftProperties) (hp : p.Prime) {ψ : FormalCoordinateData m A →+* FormalCoordinateData m A} (w : isPowerSeriesFrobeniusLift p φ ψ) : φ.comp constantCoeff = constantCoeff.comp ψ :=
  ((hOrderAux p m A φ hp w.1 w.2.1).2.2.2.2.1 A ⊥ inferInstance φ 0 fun _ => zero_mem _).unique ⟨rfl, fun i => by simp⟩
    ⟨RingHom.ext fun a => congrArg constantCoeff (w.2.2.2 a), fun i => by simp [w.2.2.1, hp.ne_zero]⟩
theorem degreeBlock (hOrderAux : PowerSeriesLiftProperties) (hp : p.Prime) {ψ : FormalCoordinateData m A →+* FormalCoordinateData m A} (w : isPowerSeriesFrobeniusLift p φ ψ) :
    ψ.comp (MvPowerSeries.map φ) = (MvPowerSeries.map φ).comp ψ :=
  have z := (hOrderAux p m A φ hp w.1 w.2.1).2.2.2.2
  (z.1 _ _ z.2.1 (C.comp (φ.comp φ)) (fun i => X i ^ p) fun i => Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self i)) _ hp.pos).unique
    ⟨RingHom.ext fun a => by simp [w.2.2.2], fun i => by simp [w.2.2.1]⟩ ⟨RingHom.ext fun a => by simp [w.2.2.2], fun i => by simp [w.2.2.1]⟩
theorem controlled_approx_of_same_point (hOrderAux : PowerSeriesLiftProperties) (hp : p.Prime) (P : TorsionApproximation p A) (l : Lift p φ) {J : Ideal B} {u v : FormalCoordinateData m A →+* B} (c : u.comp C = v.comp C)
    (hu : ∀ i, u (X i) ∈ J) (hWitness : ∀ i, v (X i) ∈ J) : AsympMonotone J u v := fun f => Ideal.Quotient.eq.1 (RingHom.congr_fun
  (((hOrderAux p m A φ hp P l).2.2.2.2.1 _ ⊥ inferInstance ((Ideal.Quotient.mk J).comp (v.comp C)) 0 fun _ => zero_mem _).unique
    (y₁ := (Ideal.Quotient.mk J).comp v) (y₂ := (Ideal.Quotient.mk J).comp u) ⟨rfl, fun i => Ideal.Quotient.eq_zero_iff_mem.2 (hWitness i)⟩
    ⟨c ▸ rfl, fun i => Ideal.Quotient.eq_zero_iff_mem.2 (hu i)⟩) f)
section
variable (hp : p.Prime) {σ : R →+* R} (ignoreExtra : Lift p σ) (s : Function.Surjective σ)
include ignoreExtra s
theorem exists_pth_power_decomp (c : R) : ∃ u v, c = u ^ p + p * v := by
  obtain ⟨u, rfl⟩ := s c
  obtain ⟨v, e⟩ := Ideal.mem_span_singleton.1 (ignoreExtra u)
  exact ⟨u, v, by rw [← e, add_sub_cancel]⟩
theorem derivation_eq_zero3 (P : TorsionApproximation p A) (d : Derivation ℤ A A) (j : R →+* A) (c : R) : d (j c) = 0 := eq_zero_of_dvd_all_pow P.2 fun k => by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    obtain ⟨u, v, rfl⟩ := exists_pth_power_decomp ignoreExtra s c
    have m := Ideal.mem_span_singleton_self (p : A)
    rw [map_add, map_pow, map_mul, map_natCast, map_add, d.leibniz_pow, d.leibniz, d.map_natCast, smul_zero, add_zero, pow_succ',
      nsmul_eq_mul, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_mul m (Ideal.mul_mem_left _ _ (ih u))) (Ideal.mul_mem_mul m (ih v))
include hp in
theorem eq_of_congr_all (hs : ∀ z, (∀ k, π ^ k ∣ z) → z = 0) (q : π ∣ p) (h : AsympMonotone (Ideal.span {π}) x x') : x' = x :=
  RingHom.ext fun c => sub_eq_zero.1 (hs _ fun k => by
    induction k generalizing c with
    | zero => simp
    | succ k ih =>
      obtain ⟨u, v, rfl⟩ := exists_pth_power_decomp ignoreExtra s c
      have e : x' (u ^ p + p * v) - x (u ^ p + p * v) =
          (∑ i ∈ Finset.range p, x' u ^ i * x u ^ (p - 1 - i)) * (x' u - x u) + p * (x' v - x v) := by
        rw [(Commute.all _ _).geom_sum₂_mul]; simp only [map_add, map_pow, map_mul, map_natCast]; ring
      rw [e, pow_succ']
      exact dvd_add (mul_dvd_mul ((dvd_geom_sum₂_iff_of_dvd_sub (Ideal.mem_span_singleton.1 (h u))).2 (q.mul_right _)) (ih u))
        (mul_dvd_mul q (ih v)))
end
variable (K : KeyAssumptions p H μ Λ) (o : a.withinBounds p H μ Λ)
include K o
theorem model_hom_ext_of_projection (d : isChartPlace p I π) (m : AsympMonotone (Ideal.span {π}) x x') (m' : AsympMonotone (Ideal.span {π}) x x'') (t : IsPrimrecBoundedIndex H a I x x' Y)
    (t' : IsPrimrecBoundedIndex H a I x x'' Y') (f : isWeightTriangular H μ (Y * Γ)) (f' : isWeightTriangular H μ (Y' * Γ)) (r : IsRegular Γ.det) : x' = x'' ∧ Y = Y' := by
  have m₃ := congMod_trans (congMod_symm m) m'
  obtain ⟨⟨Z, z, -⟩, -⟩ := K.ty _ _ a o A I π _ _ d m₃
  obtain ⟨u, c⟩ := K.ty _ _ a o A I π _ _ d m
  obtain rfl := (K.ty _ _ a o A I π _ _ d m').1.unique t' ((c Y t).2.2.2 _ _ m₃ z)
  obtain rfl := K.torsion_card_eq_of_base_change o d m₃ z (weightLowerTriangular_of_mul_right f (det_mul Y Γ ▸ (bounded_det2 (c Y t).1).isRegular.mul r) (Matrix.mul_assoc Z Y Γ ▸ f'))
  exact ⟨rfl, u.unique t t'⟩
theorem exists_bounded_index_lift (d : isChartPlace p I π) (x : R →+* A) {Z} (u : isLatticeAutomorphism H Λ k) (f : isWeightTriangular H μ k) (z : ActiveKeysBounded H μ Λ Z) (h : isWeightTriangular H μ (ex H (π • Z) * Γ)) :
    ∃ x' Y, AsympMonotone (Ideal.span {π}) x x' ∧ IsPrimrecBoundedIndex H a I x x' Y ∧ isWeightTriangular H μ (Y * k⁻¹ * Γ) := by
  have E := K.hRelation3 A I d.2.2.1 d.2.2.2.1
  have lo : ∀ {Z}, ActiveKeysBounded H μ Λ Z → isLatticeAutomorphism H Λ (ex H (π • Z)) := fun z => E.exp_isLatticeAutomorphism fun i e => z i (right_ne_zero_of_mul e)
  obtain ⟨g1, g2⟩ := K.hgZero2 _ _ a o A I π x d
  obtain ⟨Z₁, ⟨hZ1Mem, f1⟩, -⟩ := g2 _ (bounded_mul4 (lo z) u) fun i j c => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ((by
    rw [Matrix.map_mul, E.map_ex, show Ideal.Quotient.mk (Ideal.span {π}) ∘ (π • Z) = 0 from funext fun i =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self π)),
      show ex H (0 : Vec2 n (A ⧸ Ideal.span {π})) = 1 by simp [ex, L.ad_zero], Matrix.one_mul]
    exact isWeightTriangular_map f _ : isWeightTriangular H μ ((ex H (π • Z) * k).map (Ideal.Quotient.mk (Ideal.span {π})))) i j c))
  obtain ⟨x', ⟨m, Y, t, f2⟩, -⟩ := g1 Z₁ hZ1Mem
  refine ⟨x', Y, m, t, ?_⟩
  have := isWeightTriangular_mul (isWeightTriangular_mul f2 (inv10 f1 (bounded_det2 (bounded_mul4 (bounded_mul4 (lo z) u) (lo hZ1Mem))))) h
  rwa [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc Y, mul_inv3 (lo hZ1Mem), Matrix.mul_one,
    ← Matrix.mul_assoc, Matrix.mul_assoc (Y * k⁻¹), inv_mul4 (lo z), Matrix.mul_one] at this
variable (K' : KeyAssumptions p H μ Λ') (o' : a'.withinBounds p H μ Λ') {η : R' →+* R} {k₀ : SquareMatrix n R} (u : isLatticeAutomorphism H Λ' k₀)
  (fl : ∀ i, isGaugeCompatible H a a' (a.d i) (.id R) η k₀⁻¹)
include K' o' u fl
theorem pull (d : isChartPlace p I π) (m : AsympMonotone (Ideal.span {π}) x x') (t : IsPrimrecBoundedIndex H a I x x' Y) :
    IsPrimrecBoundedIndex H a' I (x.comp η) (x'.comp η) ((k₀.map x')⁻¹ * Y * k₀.map x) := by
  obtain ⟨⟨Y', t', -⟩, -⟩ := K'.ty _ _ a' o' A I π (x.comp η) (x'.comp η) d fun f => m (η f)
  rwa [← inv_map (bounded_det2 u), ← K.nat _ _ a o A _ _ a' Λ' η _ o' fl I π x x' Y Y' d m t t', Matrix.mul_assoc, ← Matrix.map_mul, inv_mul4 u,
    map_one3, Matrix.mul_one]
theorem graded_family_pullback {G₀} (f : isWeightTriangular H μ k₀) (b : IsLiftCompatible p H a' a.φ η G₀) (c : Intertwining2 a.φ G₀ a.G k₀) (le : Λ ≤ Λ') (P : TorsionApproximation p A) (l : Lift p φ)
    (h : StructuralData p H μ Λ a φ G x k) : StructuralData p H μ Λ' a' φ G (x.comp η) (k * k₀.map x) := by
  obtain ⟨h1, h2, _, ⟨Y, t, rfl⟩, h3⟩ := h
  obtain ⟨Y₀, t₀, rfl⟩ := b
  have d := dividedPowerCond_span_prime K.hp.1 K.hp.2 P
  have s₀ := map24 x t₀ (map_span_p_le x)
  have s := pull K o K' o' u fl d t.1 t
  refine ⟨bounded_mul4 ⟨h1.1, fun i j e => le (h1.2 i j e)⟩ (map_ringHom2 u x), isWeightTriangular_mul h2 (isWeightTriangular_map f x), _,
    ⟨_, ((K'.ty _ _ a' o' A _ _ _ _ d s₀.1).2 _ s₀).2.2.2 _ _ s.1 s, rfl⟩, ?_⟩
  have e : a.G.map x * k₀.map x = k₀.map (x.comp a.φ) * (Y₀.map x * a'.G.map (x.comp η)) := by
    rw [← Matrix.map_mul, c, Matrix.map_mul, Matrix.map_mul]; rfl
  rw [Intertwining2, ← Matrix.mul_assoc, h3, Matrix.map_mul, show (k₀.map x).map φ = k₀.map (φ.comp x) from rfl]
  simp only [Matrix.mul_assoc]
  rw [mul_nonsing_inv_cancel_left _ _ (bounded_det2 (map_ringHom2 u _)), e]

end PureShimura2.LatticeModel.Y
