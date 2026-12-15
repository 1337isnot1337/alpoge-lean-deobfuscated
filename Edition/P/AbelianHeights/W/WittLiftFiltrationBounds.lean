/- Reading edition
Relates Witt vector evaluations to their zeroth coefficients and weighted degree to total
degree, then proves filtration level bounds for lifted projection data.
-/

module
public import P.AbelianHeights.P.ProjectionLiftConeConstruction

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open MvPolynomial ArithmeticCore.V.Vojta AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials Fintype

namespace projectionCone_wittBound
open GradedHeightReduction

theorem totalDegree_le_of_isWeightedHomogeneous {σ R : Type} [CommSemiring R] {w : σ → ℕ} (hw : ∀ i, 1 ≤ w i) {P : MvPolynomial σ R}
    {D : ℕ} (hP : P.IsWeightedHomogeneous w D) : P.totalDegree ≤ D := by
  classical
  refine Finset.sup_le fun c hc => ?_
  rw [← hP (MvPolynomial.mem_support_iff.1 hc), Finsupp.weight_apply]
  simp only [Finsupp.sum]
  exact Finset.sum_le_sum fun i _ => by simpa using Nat.le_mul_of_pos_right (c i) (hw i)

theorem wittVector_coeff_zero_aeval {p : ℕ} [Fact p.Prime] {σ S : Type} [CommRing S] (Y : σ → WittVector p S)
    (G : MvPolynomial σ ℤ) : (aeval Y G).coeff 0 = aeval (fun l => (Y l).coeff 0) G := by
  induction G using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C, algebraMap_int_eq, eq_intCast, map_intCast]
    exact map_intCast (WittVector.constantCoeff (p := p) (R := S)) c
  | add f g hf hg => rw [map_add, WittVector.add_coeff_zero, hf, hg, map_add]
  | mul_X f l hf => rw [map_mul, WittVector.mul_coeff_zero, hf, map_mul, aeval_X, aeval_X]

variable {ι α β γ K : Type} [Fintype α] [Fintype β] [Fintype γ] [Field K] [CharZero K]

theorem witt_lift_eval_relation {s ρ n m : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι}
    (π : WeightedAlgebraicPresentation s ρ w θ u v n) {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    (Y : CoordinateFamily p ((π.cone2 m).θ ⊕ (π.cone2 m).η) S) (hY : (π.cone2 m).IsPoint2 Y) :
    π.F.eval₂ (aeval (R := ℤ) fun k : Fin (n + 2) => (Y (Sum.inl k)).coeff 0).toRingHom
        ((Y (Sum.inr ())).coeff 0) = 0 ∧
      IsUnit (aeval (fun k : Fin (n + 2) => (Y (Sum.inl k)).coeff 0) π.Δ) ∧
      IsUnit ((Polynomial.derivative π.F).eval₂
        (aeval (R := ℤ) fun k : Fin (n + 2) => (Y (Sum.inl k)).coeff 0).toRingHom ((Y (Sum.inr ())).coeff 0)) := by
  have hl : (fun l => (Y l).coeff 0) = Sum.elim (fun k : Fin (n + 2) => (Y (Sum.inl k)).coeff 0)
      fun _ : Unit => (Y (Sum.inr ())).coeff 0 := by
    funext l; rcases l with k | ⟨⟩ <;> rfl
  obtain ⟨h1, c, h2⟩ := hY
  have e1 := congrArg (fun z : WittVector p S => z.coeff 0) (h1 (polyToMv π.F) (Ideal.subset_span rfl))
  simp only [WittVector.zero_coeff] at e1
  erw [wittVector_coeff_zero_aeval, hl, aeval_polyToMv] at e1
  erw [wittVector_coeff_zero_aeval, hl] at h2
  change IsUnit (aeval _ (rename Sum.inl π.Δ * polyToMv (Polynomial.derivative π.F))) at h2
  erw [map_mul, aeval_rename, aeval_polyToMv, Sum.elim_comp_inl, IsUnit.mul_iff] at h2
  exact ⟨e1, h2⟩

end projectionCone_wittBound

open projectionCone_wittBound GradedHeightReduction in
public theorem witt_filtration_level_bound : projectionCone_wittBound := by
  intro ι α β γ K _ _ _ _ _ s ρ b n m p₀ w θ u v π ha hm hW2 d p _ hp x hx
  dsimp only at hp
  obtain ⟨a₀, ha₀⟩ := ha
  obtain ⟨i₀, j₀, hPoint⟩ := π.point
  have hwt := π.ne_zero.1
  have hsub : (π.F.natDegree - 1) * π.wt ≤ π.F.natDegree * π.wt := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hp' : p₀ < p := by omega
  have hd := fun j => witt_lift_eval_relation π (x j) (hx j)
  let e : Option (Fin (n + 2)) → CoordIndex (π.cone2 m).depth := fun o =>
    o.elim ⟨(Sum.inr (), 0), by exact Nat.one_pos⟩ fun k => ⟨(Sum.inl k, 0), by exact Nat.zero_lt_two⟩
  have he : Function.Injective e := by
    intro o o' h
    have h' := congrArg (fun v : CoordIndex (π.cone2 m).depth => v.1.1) h
    rcases o with _ | k <;> rcases o' with _ | k' <;> simp only [e, Option.elim] at h' <;>
      first | rfl | exact absurd h' (by simp) | exact congrArg some (Sum.inl_injective h')
  have hUniversal : ∀ (S : Type) [CommRing S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (Y : CoordinateFamily p ((π.cone2 m).θ ⊕ (π.cone2 m).η) S)
      (Q : MvPolynomial (Option (Fin (n + 2))) (PrimeCoordinates.PrimeFieldClosure p)),
      ev (PrimeCoordinates.PrimeFieldClosure p) _ Y (rename e Q) =
        aeval (fun o => o.elim ((Y (Sum.inr ())).coeff 0) fun k => (Y (Sum.inl k)).coeff 0) Q := by
    intro S _ _ Y Q
    show aeval _ (rename e Q) = _
    rw [aeval_rename]
    exact congrArg (fun g => aeval g Q) (funext fun o => by rcases o with _ | k <;> rfl)
  let D : Fin d → (PrimeCoordinates.PrimeFieldClosure p)ˣ := fun j => (hd j).2.1.unit
  let z : Fin d → ι → PrimeCoordinates.PrimeFieldClosure p := fun j i => ((D j)⁻¹ : (PrimeCoordinates.PrimeFieldClosure p)ˣ).1 *
    (π.num (some i)).eval₂ (aeval (R := ℤ) fun k : Fin (n + 2) => (x j (Sum.inl k)).coeff 0).toRingHom
      ((x j (Sum.inr ())).coeff 0)
  have hpj := fun j => hPoint (PrimeCoordinates.PrimeFieldClosure p) (fun k : Fin (n + 2) => (x j (Sum.inl k)).coeff 0)
    ((x j (Sum.inr ())).coeff 0) (D j) (hd j).2.1.unit_spec.symm (hd j).1
  have hz : ∀ j, Specialises2 w (z j) := fun j => (hpj j).1
  obtain ⟨c, hc, hP⟩ := hW2 p hp' d m z i₀ hz
  choose P hDegLe76 hIdAux using hP
  refine ⟨fun f : γ × α => rename e (P f.1 f.2), fun f => ⟨?_, ?_, ?_⟩, fun j => ⟨(j₀, a₀), ?_⟩,
    fun S _ _ Y hY => ⟨fun f f' => ?_, fun f τ hτ => ?_⟩⟩
  · have := isWeightedHomogeneous_rename he
      (w' := fun v : CoordIndex (π.cone2 m).depth => (π.cone2 m).lossWeight v.1.1 * p ^ v.1.2)
      (fun o => by
        rcases o with _ | k
        · show (π.cone2 m).lossWeight (Sum.inr ()) * p ^ 0 = π.wt
          rw [pow_zero, mul_one]; rfl
        · show (π.cone2 m).lossWeight (Sum.inl k) * p ^ 0 = 1
          rw [pow_zero, mul_one]; rfl) (hDegLe76 f.1 f.2)
    rw [show p * m + (b * m + (π.F.natDegree - 1) * π.wt) = (p + b) * m + (π.F.natDegree - 1) * π.wt by ring]
    exact this
  · refine (totalDegree_rename_le _ _).trans ((totalDegree_le_of_isWeightedHomogeneous (w := fun o => o.elim π.wt fun _ => 1)
      (fun o => by rcases o with _ | k <;> simp <;> omega) (hDegLe76 f.1 f.2)).trans ?_)
    have : b * m + (π.F.natDegree - 1) * π.wt < p := by omega
    calc (p + b) * m + (π.F.natDegree - 1) * π.wt = p * m + (b * m + (π.F.natDegree - 1) * π.wt) := by ring
      _ ≤ p * m + p := by omega
      _ = p * (m + 1) := by ring
  · have h0 := isWeightedHomogeneous_rename he (w := fun _ => 0)
      (w' := fun v : CoordIndex (π.cone2 m).depth => v.1.2) (fun o => by rcases o with _ | k <;> rfl)
      (P := P f.1 f.2) (D := 0) (fun c _ => by simp [Finsupp.weight_apply])
    unfold weightedTotalDegree
    exact Finset.sup_le fun c hc => (h0 (MvPolynomial.mem_support_iff.1 hc)).le.trans zero_le_one
  · show ev _ _ (x j) (rename e (P j₀ a₀)) ≠ 0
    rw [hUniversal]
    have h := hIdAux j₀ a₀ (PrimeCoordinates.PrimeFieldClosure p) (fun k : Fin (n + 2) => (x j (Sum.inl k)).coeff 0)
      ((x j (Sum.inr ())).coeff 0) (D j) (hd j).2.1.unit_spec.symm (hd j).1
    dsimp only at h
    rw [h]
    have hu := (hpj j).2.1
    dsimp only at hu
    have hθ : z j (θ a₀) = 1 := by
      have := hz j (X (θ a₀) - 1) (by simp [ha₀])
      simpa [sub_eq_zero] using this
    obtain ⟨h12, h3⟩ := IsUnit.mul_iff.1 hu
    obtain ⟨h1, h2⟩ := IsUnit.mul_iff.1 h12
    refine mul_ne_zero (hd j).2.2.ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc j)
      (pow_ne_zero _ (mul_ne_zero h3.ne_zero fun h0 => one_ne_zero (hθ.symm.trans h0))))
      (pow_ne_zero _ h2.ne_zero)) (pow_ne_zero _ h1.ne_zero)))
  · obtain ⟨hF, hΔ, -⟩ := witt_lift_eval_relation π Y hY
    have hl : (fun l => (Y l).coeff 0) = Sum.elim (fun k : Fin (n + 2) => (Y (Sum.inl k)).coeff 0)
        fun _ : Unit => (Y (Sum.inr ())).coeff 0 := by
      funext l; rcases l with k | ⟨⟩ <;> rfl
    have hW : ∀ g : γ × α, (aeval Y ((π.cone2 m).W g)).coeff 0 =
        ((π.num (some (v g.1))).eval₂ (aeval (R := ℤ) fun k : Fin (n + 2) => (Y (Sum.inl k)).coeff 0).toRingHom
            ((Y (Sum.inr ())).coeff 0) *
          (π.num (some (θ g.2))).eval₂ (aeval (R := ℤ) fun k : Fin (n + 2) => (Y (Sum.inl k)).coeff 0).toRingHom
            ((Y (Sum.inr ())).coeff 0)) ^ m := by
      intro g
      erw [wittVector_coeff_zero_aeval, hl]
      change aeval _ ((polyToMv (π.num (some (v g.1))) * polyToMv (π.num (some (θ g.2)))) ^ m) = _
      erw [map_pow, map_mul, aeval_polyToMv, aeval_polyToMv]
    show _ * ev _ _ Y (rename e (P f.1 f.2)) = _ * ev _ _ Y (rename e (P f'.1 f'.2))
    have h1 := hIdAux f.1 f.2 S _ _ hΔ.unit hΔ.unit_spec.symm hF
    have h2 := hIdAux f'.1 f'.2 S _ _ hΔ.unit hΔ.unit_spec.symm hF
    dsimp only at h1 h2
    rw [hUniversal, hUniversal, h1, h2]
    erw [hW f', hW f]
    ring
  · show ev _ _ _ (rename e (P f.1 f.2)) = ev _ _ Y (rename e (P f.1 f.2))
    rw [hUniversal, hUniversal]
    have hCoeffZero : ∀ k : ℕ, (τ ^ k).coeff 0 = 1 := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, hτ, one_mul]
    simp only [WittVector.mul_coeff_zero, hCoeffZero, one_mul]

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
