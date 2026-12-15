/- Reading edition
Builds an Euler‑type derivation at a point scaling homogeneous elements by their degree.
Shows that the vanishing‑order condition on automorphic functions propagates valuation
bounds of derivations along group translates.
-/

import P.PureShimura.R.ResidueReductionOfAlgebraicSeries

set_option autoImplicit false
noncomputable section
namespace PureShimura2.keyEstimate
open PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius PureShimura2.ModPFrobenius.P PureShimura2.Lattice3 MvPowerSeries IsLocalRing Matrix
open scoped Classical
variable {T : AuxiliaryBounds} {m : T.termModel} {V : ValuationSubring ℂ} {Δ : Subgroup T.G} {x : T.X} {η : T.G} {p : ℕ} {f : T.R} {I : LayeredIndex m} {τ : ExponentVector T}

theorem eulerDerivation3 (x : T.X) : ∃ ε, isChartPlace x ε ∧ ∀ j f, T.extendedDegree j f → ε f = T.ev x f * j := ⟨.mk' (fun f => T.ev x ((T.indicatorWeight f).derivative.eval 1))
  fun f g => by simp, ⟨fun f g => by simp [torusCoaction_eval_one, mul_comm, add_comm], fun a => by simp [Polynomial.algebraMap_apply]⟩,
  fun j f h => by simp [torusCoaction_homogeneous h, Polynomial.derivative_monomial]⟩
theorem valuation_lt_one_of_chart (G : TaggedIndex m V p) {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} {s δ Φ φ} (coordForm : StructuralData p r x s δ Φ φ) (c : IsGoodPoint4 m V x I τ) {j : ℕ}
    (d : T.extendedDegree j f) (i : rescaleRange V (τ f)) (z : V.valuation (T.ev x f) < 1) (n : ¬ ∀ b, V.valuation (coeff (.single b 1) (τ f)) < 1) :
    ∃ i, ∀ v, isChartPlace x v → (∀ b, v (m.z (I b)) ∈ V) → V.valuation (v f) < 1 → (∀ b, V.valuation (v (Φ i (m.z (I b)))) < 1) →
      ∀ b, V.valuation (v (m.z (I b))) < 1 := by
  obtain ⟨v, l, ⟨t1, t2⟩, hSpec⟩ := coordForm.tg
  obtain ⟨ε, e1, e2⟩ := eulerDerivation3 x
  obtain ⟨_, _, _, -, hRelation3⟩ := G.2
  have hResidueZero : ∀ a : V, residue V a = 0 ↔ V.valuation a.1 < 1 := fun a => (residue_eq_zero_iff a).trans (V.valuation_lt_one_iff a)
  have hEvZ : ∀ i, ε (m.z i) = T.ev x (m.z i) := fun i => by rw [e2 1 _ (m.hOneLeZ2 i), Nat.cast_one, mul_one]
  have hEvPhi : ∀ j i, ε (Φ j (m.z i)) = T.ev x (m.z i) := fun j i => by
    rw [e2 1 _ fun t y => show T.ev (t • y) (Φ j _) = _ * T.ev y (Φ j _) by
      rw [(coordForm.pf j).pb, (coordForm.pf j).pb, T.stabilizer_proj_eq_of_cond_indep, smul_smul, mul_comm (s j), mul_smul]
      exact m.hOneLeZ2 i t _, (coordForm.pf j).pb, (coordForm.fix.2 j).1, Nat.cast_one, mul_one]
  let w : Fin (T.n + 1) → T.R →+ ℂ := Fin.cons ε fun i => (v i).toAddMonoidHom
  have hW : ∀ a, isChartPlace x (w a) := Fin.cases e1 fun i => ⟨t1 i, fun a => show v i _ = 0 by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, show v i 1 = 0 by simpa using t1 i 1 1, smul_zero]⟩
  let M : Fin T.n → Matrix (Fin (T.n + 1)) (Fin (T.n + 1)) V := fun j b' b =>
    ⟨_, (valuation_map_eq_one2 (coordForm.pf j) c ((coordForm.fix.2 j).1.symm ▸ coordForm.fix.1) (intCastMatrixHom m V (I b'))).1 (.single b 1)⟩
  have dt : ∀ u (h : isChartPlace x u) (q : ∀ b, u (m.z (I b)) ∈ V) g (i : rescaleRange V (τ g)), (residue V ∘ fun b => ⟨_, q b⟩) ⬝ᵥ
      (residue V ∘ fun b => ⟨_, i (.single b 1)⟩) = residue V ⟨u g, (integral_of_inputs G c h i).1 q⟩ := fun u h q g i =>
    ((residue V).map_dotProduct _ _).symm.trans (congrArg _ (Subtype.ext ((map_sum V.subtype _ _).trans (shiftDerivation G c h g).symm)))
  have q0 : ∀ b, ε (m.z (I b)) ∈ V := fun b => (hEvZ _).symm ▸ c.1.1 _
  have hValNotLt : ¬ V.valuation (ε (m.z (I 0))) < 1 := fun o => c.2.1.elim fun a u => u.2.not_lt (by
    rw [logHeight2, mul_left_comm, map_mul (T.ev x), ← hEvZ]
    exact valuation_mul_lt_one9 o (m.ev_mem_of_coords_mem c.1.1 _ (mul_mem (m.monomial_mem2 V a) (jacobian_mem_coordAlgebra G I))))
  refine (ratio_scalar_descends V V.toSubring (residue V) (fun a => (hResidueZero a).1) M (of fun b a => w a (m.z (I b))) (Ne.isUnit fun o => ?_)
    (fun j => Fin.cons 1 (l j)) (fun j => Matrix.ext fun b a => ?_) (fun _ => rfl) (fun j i o => (hSpec j i).2.trans (if_neg o.symm))
    (fun j => ((hSpec j j).2.trans (if_pos rfl)).trans_lt hRelation3.exists_poly_derivation_extends.1) (y := residue V ∘ fun b => ⟨_, q0 b⟩)
    (η := residue V ∘ fun b => ⟨_, i (.single b 1)⟩) (fun o => hValNotLt ((hResidueZero _).1 (congrFun o 0))) (fun j => funext fun b =>
      (dotProduct_comm _ _).trans ((dt ε e1 q0 _ (valuation_map_eq_one2 (coordForm.pf j) c ((coordForm.fix.2 j).1.symm ▸ coordForm.fix.1) (intCastMatrixHom m V (I b))).1).trans
        (congrArg _ (Subtype.ext ((hEvPhi j _).trans (hEvZ _).symm))))) (fun o => n fun b => (hResidueZero _).1 (congrFun o b))
    ((dt ε e1 q0 f i).trans ((hResidueZero _).2 ((congrArg _ (e2 j f d)).trans_lt (valuation_mul_lt_one9 z (natCast_mem V j)))))).imp fun j h u a q hFirst hSecond b =>
      (hResidueZero ⟨_, q b⟩).1 (congrFun (h _ ((dt u a q f i).trans ((hResidueZero _).2 hFirst)) (funext fun b => (dotProduct_comm _ _).trans
        ((dt u a q _ (valuation_map_eq_one2 (coordForm.pf j) c ((coordForm.fix.2 j).1.symm ▸ coordForm.fix.1) (intCastMatrixHom m V (I b))).1).trans ((hResidueZero _).2 (hSecond b))))) b)
  · obtain ⟨a, a0, a1⟩ := exists_mulVec_eq_zero_iff.2 o
    have k : ∀ g, ∑ i, a i * w i g = 0 := fun g => by
      simp only [shiftDerivation G c (hW _) g, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun b _ => by
        simp only [← mul_assoc, ← Finset.sum_mul]
        exact mul_eq_zero_of_left ((dotProduct_comm a fun i => w i (m.z (I b))).trans (congrFun a1 b)) _
    have hSumEq := congrFun (t2 (a 0) (fun i => a i.succ) fun i => hEvZ i ▸ (Fin.sum_univ_succ _).symm.trans (k (m.z i)))
    have := k (m.z (I 0))
    rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left (hSumEq i) _, add_zero] at this
    exact a0 (funext (Fin.cases ((mul_eq_zero.1 this).resolve_right fun o : ε _ = 0 => hValNotLt (by rw [o, map_zero]; exact zero_lt_one)) hSumEq))
  · rw [mul_diagonal, mul_apply]
    refine ((Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (shiftDerivation G c (hW a) (Φ j (m.z (I b)))).symm).trans ?_
    exact Fin.cases ((hEvPhi j _).trans ((mul_one _).trans (hEvZ _)).symm) (fun i => ((hSpec j i).1 _).trans (mul_comm _ _)) a

variable (m V Δ x f) in
def Admissible8 : Prop := f ∈ m.B V ⊥ ∧ (∀ y I τ, IsGoodPoint4 m V y I τ → rescaleRange V (τ f)) ∧ VanishesAtPoint V Δ x f
theorem Admissible8.modularAction (hInjective28 : GoodPointStatement) (G : TaggedIndex m V p) (hClosure26 : PrimeFieldClosure2 m V Δ) (h : Admissible8 m V Δ x f) (a : η ∈ Δ) : Admissible8 m V Δ x (T.ρ η f) :=
  ⟨((hClosure26 η a).1.1 f).2 h.1, fun y I τ c => ((hInjective28 T m V p G ((1 : ℂˣ) • η⁻¹ • y)).1 ((one_smul ℂˣ (η⁻¹ • y)).symm ▸ ((hClosure26 _ (inv_mem a)).1.2 y).2 c.1)).elim
    fun _ ⟨_, c'⟩ => (chain_of_normal G (fun x f => by rw [one_smul, ev_rho]) c.2.2.1 c' ((hClosure26 η a).2 y I τ c) f).1 (h.2.1 _ _ _ c'),
    fun γ b t u => by rw [ev_rho, T.stabilizer_proj_eq_of_cond_indep, ← mul_smul]; exact h.2.2 _ (mul_mem (inv_mem a) b) t u⟩
theorem trace_height_bound (hInjective28 : GoodPointStatement) (intervalProjection2 : integral_expansion_and_rigid_ring_maps) (eg : exists_etale_subgroup_with_invariants) (G : TaggedIndex m V p) (hClosure26 : PrimeFieldClosure2 m V Δ) (le : m.Γ ≤ Δ) (pt : m.CoordinateFamily V x) (hWittInputs : m.CoordinatesIn AlgNumbers x)
    (h : Admissible8 m V Δ x f) (a : η ∈ Δ) (c : IsGoodPoint4 m V (η • x) I τ) {v} (d : isChartPlace (η • x) v) (q : ∀ b, v (m.z (I b)) ∈ V)
    (z : ∀ g ∈ m.A V ⊤, VanishesAtPoint V Δ x g → V.valuation (v g) < 1) : V.valuation (v f) < 1 := by
  have k := fun γ (b : γ ∈ m.Γ) => h.modularAction hInjective28 G hClosure26 (le b)
  obtain ⟨A, l, e, fx⟩ := eg T m V p G _ I τ c (smul8 hWittInputs η) {f} fun g b γ o => Finset.mem_singleton.1 b ▸ (k γ o).2.1 _ _ _ c
  have l' : m.logT A := ⟨l.1, l.2.1, l.2.2⟩
  obtain ⟨u, u1, hUSpec, hUBound⟩ := exists_separating_function4 G l e c.1 (smul8 hWittInputs η)
  obtain ⟨_, _, _, -, hRelation3⟩ := G.2
  have := m.levelQuotient_finite l.1
  have := Fintype.ofFinite (m.IsCompatible7 A)
  have huMulMem : u * f ∈ m.B V A := mul_mem u1 (m.mem_integral_iff.2 ⟨fx f (Finset.mem_singleton_self f), (m.mem_integral_iff.1 h.1).2⟩)
  have s : ∀ γ ∈ m.Γ, V.valuation (T.ev (η • x) (T.ρ γ f) * v (T.ρ γ u)) < 1 := fun γ b => valuation_mul_lt_one9
    (one_smul ℂˣ (η • x) ▸ (k γ b).2.2 η a 1 (map_one _)) ((integral_of_inputs G c d ((intervalProjection2 T m V p G A l.1 l.2.1 e).1 _ _ _ c _ (l'.diagonal_equalizer_stable V b u1))).1 q)
  have := z _ (hRelation3.inv2 (component_bounds_assembly (m := m) (m.mem_integral_iff.1 huMulMem).1).1 (m.mem_integral_iff.1 (sum_mem fun g _ => l'.diagonal_equalizer_stable V g.out.2 huMulMem)).2) fun γ b t o => by
    rw [map_sum]
    refine V.valuation.map_sum_lt one_ne_zero fun g _ => ?_
    rw [map_mul, map_mul, mul_comm]
    exact valuation_mul_lt_one9 ((k _ g.out.2).2.2 γ b t o) (termModel.ev_mem (smul7 o (((hClosure26 γ b).1.2 x).2 pt)).1 (l'.diagonal_equalizer_stable V g.out.2 u1))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (QuotientGroup.mk 1)), outputMatrix (m.mem_integral_iff.1 huMulMem).1, map_add, map_sum, map_mul, d.1] at this
  have := V.valuation.map_sub_lt (V.valuation.map_sub_lt this (V.valuation.map_sum_lt (s := Finset.univ.erase (QuotientGroup.mk 1 : m.IsCompatible7 A))
    (f := fun g => v (T.ρ g.out.1 (u * f))) one_ne_zero fun g o => by
      rw [map_mul, d.1]
      exact V.valuation.map_add_lt (valuation_mul_lt_one9 (hUBound _ g.out.2 fun b => (Finset.mem_erase.1 o).1 ((QuotientGroup.out_eq' g).symm.trans
        (QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using b)))) ((integral_of_inputs G c d ((k _ g.out.2).2.1 _ _ _ c)).1 q))
        (s _ g.out.2))) (s 1 (one_mem _))
  simpa [hUSpec] using this
theorem exists_poly_derivation_extends (hInjective28 : GoodPointStatement) (intervalProjection2 : integral_expansion_and_rigid_ring_maps) (eg : exists_etale_subgroup_with_invariants) (G : TaggedIndex m V p) (hClosure26 : PrimeFieldClosure2 m V Δ) (le : m.Γ ≤ Δ) (hWittInputs : m.CoordinatesIn AlgNumbers x) (h : Admissible8 m V Δ x f)
    (c : IsGoodPoint4 m V x I τ) {s δ Φ} (pb : encodedChartWitness s δ Φ) (fx : s • δ • x = x) (j : ∀ v, isChartPlace x v → (∀ b, v (m.z (I b)) ∈ V) → V.valuation (v f) < 1 →
      (∀ b, V.valuation (v (Φ (m.z (I b)))) < 1) → ∀ b, V.valuation (v (m.z (I b))) < 1) (a : η ∈ Δ) (a' : δ * η * δ⁻¹ ∈ Δ) {I' τ'}
    (c' : IsGoodPoint4 m V (η • x) I' τ') {v} (d : isChartPlace (η • x) v) (q : ∀ b, v (m.z (I' b)) ∈ V)
    (z : ∀ g ∈ m.A V ⊤, VanishesAtPoint V Δ x g → V.valuation (v g) < 1) (z' : ∀ i, V.valuation (v (Φ (m.z i))) < 1) (i : m.κ) :
    V.valuation (v (m.z i)) < 1 := by
  have d' := d.comp (T.ρ η) fun g => T.ev_smul_action η g x
  obtain ⟨I₂, τ₂, c₂⟩ := (hInjective28 T m V p G _).1 (((hClosure26 _ a').1.2 x).2 c.1)
  rw [← rho_rho_inv η (m.z i)]
  refine (integral_of_inputs G c d' ((hClosure26 _ (inv_mem a)).2 _ _ _ c i)).2 (j _ d' (fun b => (integral_of_inputs G c' d ((hClosure26 η a).2 _ _ _ c' _)).1 q)
    (trace_height_bound hInjective28 intervalProjection2 eg G hClosure26 le c.1 hWittInputs (h.modularAction hInjective28 G hClosure26 a) a c' d q z) fun b => ?_)
  have := (integral_of_inputs G c₂ (d.comp Φ fun g => (pb _ g).trans (by rw [conj_pointToModel fx])) ((hClosure26 _ a').2 _ _ _ c₂ (I b))).2 fun b => z' _
  exact (congrArg (V.valuation <| v ·) (show T.ρ η (Φ (m.z (I b))) = Φ (T.ρ (δ * η * δ⁻¹) (m.z (I b))) by
    rw [automorph_action_conj pb, show δ⁻¹ * (δ * η * δ⁻¹) * δ = η by group])).trans_lt this

end PureShimura2.keyEstimate
