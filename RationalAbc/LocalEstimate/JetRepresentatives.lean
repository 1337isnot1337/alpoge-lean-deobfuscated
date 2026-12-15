import RationalAbc.LocalEstimate.SectionPolynomials

/-!
# Obtaining a rational representative at integer level c

For length e with c + e ≤ N.card · R + 1, divide a constrained
polynomial by Q = ∏ᵥ (X − bᵥ)^R. The denominator in the jet formula
is Q². Locally the j-th term acquires a unit times (X − bᵥ)^(j−R),
as level a uses exponent −a and here a = R − j. The length bound
controls infinity. In the rational span monomial shifts preserve
membership and one can cancel the nonzero denominator.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Polynomial TensorProduct RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame

open JetSteps
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}
  {k : ℕ} {b : Fin k → K} {N : Finset (OnePoint K)}
  {z : OnePoint K → LatticeFiltration (M.Sub Unit)} {R : ℕ}
  (hb : Function.Injective b) (cover : ∀ v, v ∈ N ↔ ∃ j, (b j : OnePoint K) = v)

-- Project 11 · P.M76080 · lines 15, 27–32
def nodeLevels (b : Fin k → K) (z : OnePoint K → LatticeFiltration (M.Sub Unit))
    (v : Fin k) (a : ℤ) : Submodule K M.W := slotSubspace ((z (b v)).step a)

private theorem product_test {e : ℕ} {A : Fin e → M.Sub Unit} {u : Fin e → M.W} :
    u ∈ (productSpace (M := M) A).1 ↔ ∀ j, u j ∈ slotSubspace (A j) := by
  rw [productSpace, ← Finset.inf_univ_eq_iInf, Sub.mem_finset_inf]
  have coord (j : Fin e) : matrixAction M.W
      (fun (_ : Unit) i => if i = j then (1 : K) else 0) u = fun _ => u j := by
    funext r
    change (∑ i : Fin e, (if i = j then (1 : K) else 0) • u i) = u j
    simp [ite_smul]
  simp only [Finset.mem_univ, forall_true_left]
  apply forall_congr'
  intro j
  change matrixAction M.W (fun (_ : Unit) i => if i = j then (1 : K) else 0) u ∈
    (A j).1 ↔ _
  rw [coord]
  rfl

include cover in
theorem constraint_test {e : ℕ} {x : Fin e → M.W} :
    x ∈ (constraints N id R ⊥ (fun v => (z v).step) e).1 ↔
    ∀ v, ∃ u : Fin e → M.W, (∀ j : Fin e, u j ∈ nodeLevels b z v (R - (j : ℕ) : ℤ)) ∧
      matrixAction M.W (changeMatrix (nodeMatrix (b v : OnePoint K)) e) u = x := by
  simp only [constraints, Sub.pow_bot, sup_bot_eq, ← Finset.inf_univ_eq_iInf, Sub.mem_finset_inf,
    Finset.mem_univ, forall_true_left, Sub.mem_map2, product_test, id_eq, nodeLevels, Int.cast_sub,
    Int.cast_natCast]
  constructor
  · exact fun h v => h ⟨_, (cover _).2 ⟨v, rfl⟩⟩
  · rintro h ⟨w, hw⟩
    obtain ⟨v, rfl⟩ := (cover w).1 hw
    exact h v

include hb cover
omit [Field K] in
theorem enumerate_nodes :
    N = Finset.univ.map (⟨fun v => (b v : OnePoint K), OnePoint.coe_injective.comp hb⟩ :
      Fin k ↪ OnePoint K) := by
  ext v
  simp [cover]

omit [Field K] in
theorem node_count : N.card = k := by
  rw [enumerate_nodes hb cover, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem jet_denominator (radius : ℕ) :
    denominator N id radius = halfModulus b (fun _ => 2 * radius) := by
  rw [denominator, enumerate_nodes hb cover, Finset.prod_map, halfModulus]
  exact Finset.prod_congr rfl fun v _ => by simp [linearForm, nodeMatrix, sub_eq_add_neg]

-- Project 11 · P.M76080 · lines 34–53
theorem section_of_constraints {e : ℕ} {x : Fin e → M.W}
    (hx : x ∈ (constraints N id R ⊥ (fun v => (z v).step) e).1)
    {c : ℤ} (hc : c + e ≤ (N.card * R : ℕ) + 1) :
    SectionAt b (nodeLevels b z) c
      ((embedPolynomial (halfModulus b (fun _ => R)))⁻¹ • vectorPolynomial K e x) := by
  have regular_inv {s : K} {q : K[X]} (hq : q.eval s ≠ 0) :
      (embedPolynomial q)⁻¹ ∈ regularAlgebra (s : OnePoint K) := by
    rw [mem_regularAlgebra]
    simpa using regular_quotient 1 hq
  refine ⟨fun v => ?_, fun s hs => regular_smul (regular_inv (nonzero_away _ hs))
    (value_regular (vectorPolynomial_value s e x)), ?_⟩
  · obtain ⟨u, hu, rfl⟩ := (constraint_test cover).1 hx v
    obtain ⟨q, hq, eq⟩ := factor_at (fun _ => R) hb v
    rw [vectorPolynomial_translate, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    convert lattice_generator _ (regular_inv hq) (hu j) using 1
    rw [smul_tmul', smul_tmul', eq, map_mul, map_pow, map_pow, embed_parameter,
      neg_sub, zpow_sub₀ (parameter_ne_zero _), zpow_natCast, zpow_natCast,
      smul_eq_mul, smul_eq_mul]
    congr 1
    ring
  · rw [vectorPolynomial_sum, smul_smul, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    rw [smul_tmul', smul_eq_mul, mul_assoc, mul_comm _⁻¹, ← div_eq_mul_inv]
    refine regular_tensor (regular_at_infty c (halfModulus_ne_zero _ _) ?_) trivial
    rw [natDegree_X_pow, degree_halfModulus]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [node_count hb cover] at hc
    have := j.2
    omega

-- Project 11 · P.M76080 · lines 55–71
theorem sectionSpan_of_constraints {e : ℕ} {x : Fin e → M.W}
    (hx : x ∈ (constraints N id R ⊥ (fun v => (z v).step) e).1)
    {c : ℤ} (hc : c + e ≤ (N.card * R : ℕ) + 1) :
    vectorPolynomial K e x ∈ sectionSpan b (nodeLevels b z) c :=
  (Submodule.smul_mem_iff _ (inv_ne_zero (embed_ne_zero (halfModulus_ne_zero b (fun _ => R))))).1
    (Submodule.subset_span (section_of_constraints hb cover hx hc))

set_option maxHeartbeats 600000 in
theorem sectionSpan_of_shifts {e e' : ℕ} (he : e ≤ e') {x : Fin e' → M.W}
    (hx : x ∈ (JetSteps.span N id R ⊥ (fun v => (z v).step) e e').1)
    {c : ℤ} (hc : c + e ≤ (N.card * R : ℕ) + 1) :
    vectorPolynomial K e' x ∈ sectionSpan b (nodeLevels b z) c := by
  have le : (JetSteps.span N id R ⊥ (fun v => (z v).step) e e').1 ≤
      ((sectionSpan b (nodeLevels b z) c).restrictScalars K).comap (vectorPolynomial K e') := by
    rw [JetSteps.span, Sub.pow_bot, sup_bot_eq, ← Finset.sup_univ_eq_iSup, Sub.val_finset_sup]
    refine Finset.sup_le fun i _ => ?_
    rintro _ ⟨γ, hγ, rfl⟩
    have hi : e + (X ^ (i : ℕ) : K[X]).natDegree ≤ e' := by
      have := i.2
      rw [natDegree_X_pow]
      omega
    rw [Submodule.mem_comap, vectorPolynomial_multiply hi]
    have mem := sectionSpan_of_constraints (z := z) (R := R) (e := e)
      (x := γ) (c := c) hb cover hγ hc
    exact (sectionSpan b (nodeLevels b z) c).smul_mem (embedPolynomial (X ^ (i : ℕ))) mem
  exact le hx

-- Project 11 · P.M76080 · lines 73–77
theorem sectionSpan_of_coefficients {e : ℕ} {y : Fin e → M.W}
    (hy : y ∈ (coefficients N id R ⊥ (fun v => (z v).step) e).1)
    {c : ℤ} (hc : c + e ≤ (N.card * R : ℕ) + 1) :
    vectorPolynomial K e y ∈ sectionSpan b (nodeLevels b z) c := by
  unfold coefficients at hy
  have h := sectionSpan_of_shifts hb cover (c := c) (by omega) (Sub.mem_comap2.1 hy) (by omega)
  rw [jet_denominator hb cover, vectorPolynomial_multiply (by
    simp [degree_halfModulus, node_count hb cover, mul_left_comm])] at h
  exact (Submodule.smul_mem_iff _ (embed_ne_zero (halfModulus_ne_zero _ _))).1 h

-- Project 11 · P.M76080 · lines 120–129
theorem representative_of_jet {c : ℤ} {s : K} {x : M.W}
    (hx : x ∈ slotSubspace (JetSteps.output N id R ⊥ (fun v => (z v).step) s c)) :
    ∃ w ∈ sectionSpan b (nodeLevels b z) c, HasValue s w x := by
  let e := (((N.card * R : ℕ) : ℤ) - c + 1).toNat
  rw [JetSteps.output, Int.ceil_intCast, sup_bot_eq] at hx
  obtain ⟨y, hy, eq⟩ := hx
  refine ⟨_, ?_, (show _ = x from congrFun eq ()) ▸ vectorPolynomial_value s _ y⟩
  rcases le_or_gt (c + e) ((N.card * R : ℕ) + 1 : ℤ) with hc | hc
  · exact sectionSpan_of_coefficients hb cover hy hc
  · have zero : e = 0 := by unfold e at *; omega
    have : IsEmpty (Fin e) := zero ▸ Fin.isEmpty
    change vectorPolynomial K e y ∈ _
    simp [vectorPolynomial_sum]

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame
