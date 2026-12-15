/- Reading edition
P.M88458 · How can a form be made small without losing its lower bound on integer vectors?

Let P be admissible for the matrices A a, adjoint map adj and bound t of P.M29362 in dimension
at most t. The proof gives a form Q ≤ P, admissible for the same data, and an integer matrix
of nonzero determinant whose rows have Q-value at most (t + 2)^(2t).

Factor P = UᵀU and put L x = U x. Then P[x] = ‖L x‖², and A a becomes a linear map B a with
‖B a v‖ ≤ t ‖v‖ (source lines 126–132 and 151–163). The proof constructs an injective
contraction S commuting with every B a. Injectivity ensures that the new form Q[x] = ‖S L x‖²
is positive definite (lines 173–184).

The short vectors are found one at a time. Suppose r independent ones have norm at most ρ. Let W
be their real span, and let some lattice vector lie outside W. There are two cases.

1. Some B a takes one of the short vectors out of W. The image is again a lattice vector, and
   its norm is at most tρ. It is the next short vector, and S is the identity (lines 81–86).
2. Every B a maps W into W. The adjoint of B a is again one of these maps, so every B a also
   preserves the orthogonal complement of W. Halving the complement part of all vectors therefore
   commutes with the action. The proof takes the least number n ≥ 0 of halvings after which some
   lattice vector outside W has norm at most rρ + 2 (lines 31–39). Such an n exists: subtracting
   integer multiples of the short vectors makes the part in W at most rρ, and repeated halving
   makes the other part small.

The second case keeps the lower bound 1 on nonzero lattice vectors (lines 54–66). Those in W do
not move, and for n = 0 nothing moves. If n ≥ 1, then after n − 1 halvings every lattice vector
outside W still had norm above rρ + 2. One more halving at most halves a norm, so the norm now
exceeds (rρ + 2) / 2 ≥ 1.

In dimension one with P[x] = 100x² and r = 0, the bound is 2. The norm of the vector 1 goes
10, 5, 2.5, 1.25, and Q[x] = 1.5625x².

For r ≤ t and ρ ≥ 1 both bounds are at most (t + 2)ρ (lines 68–86). Hence r vectors can be found
with norm at most (t + 2)^r, and the dimension ends the process at r ≤ t (lines 88–122). Squaring
gives (t + 2)^(2t). P.M18693 applies the result to a mean of two forms.
-/

import P.AdditionalResults.B.BoundedIntegralMatrixActions
import P.AdditionalResults.E.EquivariantContractionAndShortBases

namespace IntegralMatrixReduction

open Matrix

variable {κ σ : Type} [Fintype κ] [DecidableEq κ] {A : σ → Matrix κ κ ℤ} {adj : σ → σ} {t ρ : ℕ}
  {P Q : Matrix κ κ ℝ}

open RealInnerProductSpace MatrixOrder Module Independence4

open private scaleOrthComplement scaleOrth_one scaleOrth_of_mem mem_of_scaleOrth_mem norm_sq_scaleOrth norm_scaleOrth_le_two_mul_half scaleOrth_comm_action
  exists_outside_vector_short_projection from P.AdditionalResults.E.EquivariantContractionAndShortBases

section
variable {M V : Type} [AddCommGroup M] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {T : σ → M → M} {B : σ → V →ₗ[ℝ] V}

private structure CommutingContraction (B : σ → V →ₗ[ℝ] V) (S : V →ₗ[ℝ] V) : Prop where
  ne_zero : ∀ v ≠ 0, S v ≠ 0
  norm_le : ∀ v, ‖S v‖ ≤ ‖v‖
  comm : ∀ a v, S (B a v) = B a (S v)

private theorem contract_outside_invariant_span (adjoint : ∀ a, ∃ a', ∀ u v, ⟪B a u, v⟫ = ⟪u, B a' v⟫) {ι : M →+ V}
    (hι : IsSeparated3 ι) {r ρ : ℕ} {x : Fin r → M} (hx : ∀ k, ‖ι (x k)‖ ≤ ρ) {W : Submodule ℝ V}
    (hW : W = Submodule.span ℝ (Set.range fun k => ι (x k))) (hStable : ∀ a, ∀ v ∈ W, B a v ∈ W)
    (out : ∃ m, ι m ∉ W) : ∃ (S : V →ₗ[ℝ] V) (y : M), CommutingContraction B S ∧ (∀ m ≠ 0, 1 ≤ ‖S (ι m)‖) ∧
      (∀ k, S (ι (x k)) = ι (x k)) ∧ S (ι y) ∉ W ∧ ‖S (ι y)‖ ≤ r * ρ + 2 := by
  classical
  have ex : ∃ n : ℕ, ∃ y, ι y ∉ W ∧ ‖scaleOrthComplement W ((1 / 2) ^ n) (ι y)‖ ≤ r * ρ + 2 := by
    obtain ⟨y, hy, hn⟩ := exists_outside_vector_short_projection hx hW out
    have h0 : 0 < ‖ι y - W.starProjection (ι y)‖ + 1 := by positivity
    obtain ⟨n, h⟩ := exists_pow_lt_of_lt_one (inv_pos.2 h0) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨n, y, hy, (norm_add_le _ _).trans (add_le_add hn ?_)⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [← one_div, lt_div_iff₀ h0] at h
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n]
  obtain ⟨y, hy, hn⟩ := Nat.find_spec ex
  have hs : (0 : ℝ) < (1 / 2) ^ Nat.find ex := by positivity
  have hs' : ((1 / 2) ^ Nat.find ex : ℝ) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let p : V →ₗ[ℝ] V := W.starProjection
  let S : V →ₗ[ℝ] V := p + ((1 / 2) ^ Nat.find ex : ℝ) • (LinearMap.id - p)
  have hS : ∀ v, S v = scaleOrthComplement W ((1 / 2) ^ Nat.find ex) v := fun _ => rfl
  refine ⟨S, y, ⟨fun v hWitness h => hWitness ?_, fun v => ?_, fun a v => scaleOrth_comm_action adjoint hStable _ a v⟩, fun m hm => ?_,
    fun k => scaleOrth_of_mem _ (hW ▸ Submodule.subset_span ⟨k, rfl⟩), fun h => hy (mem_of_scaleOrth_mem hs.ne' h), hn⟩
  · rw [hS] at h
    rwa [scaleOrth_of_mem _ (mem_of_scaleOrth_mem hs.ne' (h ▸ W.zero_mem))] at h
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have e := norm_sq_scaleOrth W 1 v
    rw [scaleOrth_one] at e
    rw [hS, norm_sq_scaleOrth, e]
    gcongr
  · rw [hS]
    by_cases hmMem5 : ι m ∈ W
    · rw [scaleOrth_of_mem _ hmMem5]
      exact hι m hm
    rcases hk : Nat.find ex with _ | k
    · rw [pow_zero, scaleOrth_one]
      exact hι m hm
    · have h1 := Nat.find_min ex (m := k) (by omega)
      have h2 : r * ρ + 2 < ‖scaleOrthComplement W ((1 / 2) ^ k) (ι m)‖ := lt_of_not_ge fun h => h1 ⟨m, hmMem5, h⟩
      have h3 := norm_scaleOrth_le_two_mul_half W ((1 / 2) ^ k) (ι m)
      have h4 : (0 : ℝ) ≤ r * ρ := by positivity
      rw [pow_succ]
      linarith

private theorem contract_to_extend_short_family (adjoint : ∀ a, ∃ a', ∀ u v, ⟪B a u, v⟫ = ⟪u, B a' v⟫)
    (bound : ∀ a v, ‖B a v‖ ≤ t * ‖v‖) {ι : M →+ V} (hT : ∀ a m, ι (T a m) = B a (ι m)) (hι : IsSeparated3 ι) {r : ℕ}
    (hr : r ≤ t) (hρ : 1 ≤ ρ) {x : Fin r → M} (hx : ∀ k, ‖ι (x k)‖ ≤ ρ)
    (out : ∃ m, ι m ∉ Submodule.span ℝ (Set.range fun k => ι (x k))) :
    ∃ (S : V →ₗ[ℝ] V) (y : M), CommutingContraction B S ∧ (∀ m ≠ 0, 1 ≤ ‖S (ι m)‖) ∧ (∀ k, S (ι (x k)) = ι (x k)) ∧
      S (ι y) ∉ Submodule.span ℝ (Set.range fun k => ι (x k)) ∧ ‖S (ι y)‖ ≤ (t + 2) * ρ := by
  have hr' : (r : ℝ) ≤ t := by exact_mod_cast hr
  have hRhoOne : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  by_cases h : ∀ a k, B a (ι (x k)) ∈ Submodule.span ℝ (Set.range fun k => ι (x k))
  · obtain ⟨S, y, h1, h2, h3, h4, h5⟩ := contract_outside_invariant_span adjoint hι hx rfl
      (fun a v hWitness => Submodule.mem_comap.1 (Submodule.span_le.2
        (Set.range_subset_iff.2 fun k => Submodule.mem_comap.2 (h a k)) hWitness)) out
    exact ⟨S, y, h1, h2, h3, h4, h5.trans (by nlinarith)⟩
  · push Not at h
    obtain ⟨a, k, hk⟩ := h
    refine ⟨.id, T a (x k), ⟨fun _ h => h, fun _ => le_rfl, fun _ _ => rfl⟩, hι, fun _ => rfl, hT a _ ▸ hk, ?_⟩
    rw [hT]
    refine (bound a _).trans ((mul_le_mul_of_nonneg_left (hx k) (Nat.cast_nonneg t)).trans ?_)
    nlinarith

private theorem exists_contraction_with_short_basis (adjoint : ∀ a, ∃ a', ∀ u v, ⟪B a u, v⟫ = ⟪u, B a' v⟫) (ht : finrank ℝ V ≤ t)
    (bound : ∀ a v, ‖B a v‖ ≤ t * ‖v‖) {ι : M →+ V} (hT : ∀ a m, ι (T a m) = B a (ι m)) (hι : IsSeparated3 ι) :
    ∃ (S : V →ₗ[ℝ] V) (r : ℕ) (x : Fin r → M), CommutingContraction B S ∧ (∀ m ≠ 0, 1 ≤ ‖S (ι m)‖) ∧
      ShortSpanningFamily (S.toAddMonoidHom.comp ι) x ((t + 2) ^ t) := by
  by_contra H
  have key : ∀ r ≤ t + 1, ∃ (S : V →ₗ[ℝ] V) (x : Fin r → M), CommutingContraction B S ∧ (∀ m ≠ 0, 1 ≤ ‖S (ι m)‖) ∧
      (LinearIndependent ℝ fun k => S (ι (x k))) ∧ ∀ k, ‖S (ι (x k))‖ ≤ ((t + 2) ^ r : ℕ) := by
    intro r
    induction r with
    | zero => exact fun _ => ⟨.id, Fin.elim0, ⟨fun _ h => h, fun _ => le_rfl, fun _ _ => rfl⟩, hι,
        linearIndependent_empty_type, fun k => k.elim0⟩
    | succ r ih =>
      intro hr
      obtain ⟨S, x, h1, h2, h3, h4⟩ := ih (by omega)
      have out : ∃ m, S (ι m) ∉ Submodule.span ℝ (Set.range fun k => S (ι (x k))) := by
        by_contra h
        push Not at h
        exact H ⟨S, r, x, h1, h2, h3, h, fun k => (h4 k).trans
          (Nat.cast_le.2 (Nat.pow_le_pow_right (by omega) (by omega)))⟩
      obtain ⟨S', y, hContract, hSeparated, hFixed, hOutside, hShort⟩ := contract_to_extend_short_family (ι := S.toAddMonoidHom.comp ι) (T := T) adjoint bound
        (fun a m => (congrArg S (hT a m)).trans (h1.comm a _)) h2 (by omega) (Nat.one_le_pow _ _ (by omega)) h4 out
      have e : (fun k => (S' ∘ₗ S) (ι ((Fin.cons y x : Fin (r + 1) → M) k))) =
          Fin.cons (S' (S (ι y))) fun k => S (ι (x k)) := by
        funext k
        refine Fin.cases rfl (fun k => hFixed k) k
      refine ⟨S' ∘ₗ S, Fin.cons y x, ⟨fun v hWitness => hContract.ne_zero _ (h1.ne_zero v hWitness),
        fun v => (hContract.norm_le _).trans (h1.norm_le v), fun a v => (congrArg S' (h1.comm a v)).trans (hContract.comm a _)⟩, hSeparated,
        e ▸ linearIndependent_finCons.2 ⟨h3, hOutside⟩, fun k => ?_⟩
      refine Fin.cases (hShort.trans_eq (by push_cast; ring)) (fun k => ?_) k
      exact (congrArg norm (hFixed k)).trans_le
        ((h4 k).trans (Nat.cast_le.2 (Nat.pow_le_pow_right (by omega) (by omega))))
  obtain ⟨S, x, -, -, h, -⟩ := key (t + 1) le_rfl
  have := h.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  omega

end

private theorem exists_euclidean_equiv_of_pos_def (h : P.PosDef) :
    ∃ L : (κ → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ κ, ∀ x y, ⟪L x, L y⟫ = x ⬝ᵥ P *ᵥ y := by
  obtain ⟨U, hU, hS⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 h.isStrictlyPositive
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hS
  refine ⟨(toLinearEquiv' U hU.invertible).trans (WithLp.linearEquiv 2 ℝ _).symm, fun x y => ?_⟩
  rw [hS, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  rfl

private theorem exists_det_ne_zero_of_spanning {r : ℕ} {x : Fin r → κ → ℤ} (hx : LinearIndependent ℝ fun k => ((↑) ∘ x k : κ → ℝ))
    (span : ∀ m : κ → ℤ, ((↑) ∘ m : κ → ℝ) ∈ Submodule.span ℝ (Set.range fun k => ((↑) ∘ x k : κ → ℝ))) :
    ∃ e : κ → Fin r, (of fun i => x (e i)).det ≠ 0 := by
  have top : Submodule.span ℝ (Set.range fun k => ((↑) ∘ x k : κ → ℝ)) = ⊤ := by
    refine top_unique ((Pi.basisFun ℝ κ).span_eq ▸ Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_))
    have e : Pi.basisFun ℝ κ i = (↑) ∘ (Pi.single i 1 : κ → ℤ) := funext fun j => by simp [Pi.single_apply]
    exact e ▸ span _
  have card := finrank_span_eq_card hx
  rw [top, finrank_top, finrank_fintype_fun_eq_card] at card
  let e := Fintype.equivOfCardEq card
  have unit : IsUnit ((of fun i => x (e i)).map (↑) : Matrix κ κ ℝ) :=
    linearIndependent_rows_iff_isUnit.1 (hx.comp e e.injective)
  refine ⟨e, fun h => ((isUnit_iff_isUnit_det _).1 unit).ne_zero ?_⟩
  rw [← Int.cast_det, h, Int.cast_zero]

theorem AdmissibleForm.exists_smaller_form_with_short_vectors (h : AdmissibleForm A adj t P) (ht : Fintype.card κ ≤ t) :
    ∃ Q, AdmissibleForm A adj t Q ∧ HasShortBasis (shortVectorValueBound t) Q ∧ FormLeMul 1 Q P := by
  obtain ⟨L, hL⟩ := exists_euclidean_equiv_of_pos_def h.posDef
  have hWitness : ∀ x, quadForm2 P x = ‖L x‖ ^ 2 := fun x => by rw [quadForm2, ← hL, real_inner_self_eq_norm_sq]
  let B : σ → EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ κ := fun a => L.conj ((A a).map (↑)).mulVecLin
  have hB : ∀ a x, B a (L x) = L ((A a).map (↑) *ᵥ x) := fun a x => by simp [B, LinearEquiv.conj_apply]
  have adjoint : ∀ a u v, ⟪B a u, v⟫ = ⟪u, B (adj a) v⟫ := fun a u v => by
    obtain ⟨u, rfl⟩ := L.surjective u
    obtain ⟨v, rfl⟩ := L.surjective v
    rw [hB, hB, hL, hL, mulVec_mulVec, ← h.adjoint, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]
  have bound : ∀ a v, ‖B a v‖ ≤ t * ‖v‖ := fun a v => by
    obtain ⟨v, rfl⟩ := L.surjective v
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hB, mul_pow, ← hWitness, ← hWitness]
    exact h.bounded a v
  let ι : (κ → ℤ) →+ EuclideanSpace ℝ κ := AddMonoidHom.mk' (fun m => L ((↑) ∘ m)) fun m m' => by
    rw [← map_add]
    congr 1
    ext i
    simp
  obtain ⟨S, r, x, hS, sep, basis⟩ := exists_contraction_with_short_basis (T := fun a m => A a *ᵥ m) (ι := ι)
    (fun a => ⟨_, adjoint a⟩) (finrank_euclideanSpace.trans_le ht) bound
    (fun a m => (congrArg L (funext fun i => by simp [mulVec, dotProduct])).trans (hB a _).symm)
    fun m hm => le_of_sq_le_sq (by rw [one_pow]; exact (h.separated m hm).trans_eq (hWitness _)) (norm_nonneg _)
  let J : (κ → ℝ) →ₗ[ℝ] EuclideanSpace ℝ κ := S ∘ₗ L.toLinearMap
  have hJInj : Function.Injective J := (injective_iff_map_eq_zero J).2 fun v hWitness => by
    by_contra h
    exact hS.ne_zero _ (L.map_ne_zero_iff.2 h) hWitness
  let Q := gram ℝ fun i => J (Pi.basisFun ℝ κ i)
  have hQ : ∀ u v, u ⬝ᵥ Q *ᵥ v = ⟪J u, J v⟫ := fun u v => by
    have e : ∀ w : κ → ℝ, ∑ i, w i • J (Pi.basisFun ℝ κ i) = J w := fun w => by
      conv_rhs => rw [← (Pi.basisFun ℝ κ).sum_repr w]
      simp
    rw [← e, ← e, ← star_dotProduct_gram_mulVec, star_trivial]
  have hw : ∀ u, quadForm2 Q u = ‖J u‖ ^ 2 := fun u => by rw [quadForm2, hQ, real_inner_self_eq_norm_sq]
  have comm : ∀ a u, J ((A a).map (↑) *ᵥ u) = B a (J u) := fun a u => (congrArg S (hB a u).symm).trans (hS.comm a _)
  obtain ⟨e, he⟩ := exists_det_ne_zero_of_spanning (x := x) (basis.independent.of_comp J) fun m => by
    rw [← Submodule.apply_mem_span_image_iff_mem_span hJInj, ← Set.range_comp]
    exact basis.hSpan35 m
  refine ⟨Q, ⟨posDef_gram_of_linearIndependent ((Pi.basisFun ℝ κ).linearIndependent.map' J
    (LinearMap.ker_eq_bot.2 hJInj)), fun m hm => ?_, fun a => ?_, fun a u => ?_⟩, ⟨_, he, fun i => ?_⟩, fun u => ?_⟩
  · rw [hw]
    exact one_le_pow₀ (sep m hm)
  · refine ext_of_mulVec_single fun j => dotProduct_eq _ _ fun u => ?_
    rw [dotProduct_comm, dotProduct_comm _ u, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose,
      hQ, hQ, comm, comm, adjoint]
  · rw [hw, hw, comm, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (bound a _) 2
  · rw [hw, shortVectorValueBound, mul_comm, pow_mul, Nat.cast_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (basis.short (e i)) 2
  · rw [hw, hWitness, one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (hS.norm_le _) 2

end IntegralMatrixReduction
