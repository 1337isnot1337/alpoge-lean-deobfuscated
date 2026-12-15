/- Reading edition
Classifies vertices by active port counts, proves unique placement under capacity bounds,
and bounds the graph size of routing selected port data.
-/

module

public import P.Auxiliary.G.GraphSizeBoundsAndRankedSelection

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DyadicPortRouting
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section
attribute [local instance] Val.empty2

variable {R X PortIndex V : Type} [Fintype X] [Fintype PortIndex] [Fintype V] {J γ : ℕ}

lemma mem_iff_exists_select_by_rank {S : PortIndex → Prop} {n : ℕ} (h : dist_sq_le_of_segment S ≤ n) (j : PortIndex) : S j ↔ ∃ s : Fin n, selectByRank S s = some j :=
  ⟨fun a => ⟨⟨_, (rank_lt_card a).trans_le h⟩, select_by_rank_eq_some_iff.2 ⟨a, rfl⟩⟩, fun ⟨_, a⟩ => (select_by_rank_eq_some_iff.1 a).1⟩

lemma select_by_rank_unique_index {S : PortIndex → Prop} {i i' : ℕ} {j : PortIndex} (h : selectByRank S i = some j) (h' : selectByRank S i' = some j) : i = i' :=
  (select_by_rank_eq_some_iff.1 h).2.symm.trans (select_by_rank_eq_some_iff.1 h').2

def SizeParams (γ : ℕ) (ac : Bool → PortIndex → Prop) (j : ℕ) : Prop := ∀ b, dist_sq_le_of_segment (ac b) ≤ 2 ^ j * cond b 1 γ
def IsFirstAdmissibleIndex (γ : ℕ) (ac : X → Bool → PortIndex → Prop) (j : ℕ) (v : X) : Prop :=
  SizeParams γ (ac v) j ∧ (j = 0 ∨ ¬ SizeParams γ (ac v) (j - 1))
def vertexAtPlace (γ : ℕ) (ac : X → Bool → PortIndex → Prop) (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)] (p : Σ j, Pl j) :
    Option X := selectByRank (IsFirstAdmissibleIndex γ ac p.1) (Fintype.equivFin _ p.2)

lemma SizeParams.mono {ac : Bool → PortIndex → Prop} {i j : ℕ} (H : SizeParams γ ac i) (h : i ≤ j) : SizeParams γ ac j := fun b =>
  (H b).trans (Nat.mul_le_mul_right _ (two_pow_mono h))

variable {ac : X → Bool → PortIndex → Prop} {Pl : Fin (J + 1) → Type} [∀ j, Fintype (Pl j)]

lemma IsFirstAdmissibleIndex.unique2 {i j : ℕ} {v : X} (hi : IsFirstAdmissibleIndex γ ac i v) (hj : IsFirstAdmissibleIndex γ ac j v) : i = j := by
  have k : ∀ i j, IsFirstAdmissibleIndex γ ac i v → IsFirstAdmissibleIndex γ ac j v → j ≤ i := fun i j a b => not_lt.1 fun l =>
    b.2.resolve_left (by omega) (a.1.mono (by omega))
  exact (k _ _ hj hi).antisymm (k _ _ hi hj)

lemma exists_scheme_class (hγ : 1 ≤ γ) (h1 : card PortIndex ≤ 2 ^ J) (v : X) : ∃ j : Fin (J + 1), IsFirstAdmissibleIndex γ ac j v := by
  have e : SizeParams γ (ac v) J := fun b => ((card_le_univ _).trans h1).trans
    (Nat.le_mul_of_pos_right _ (by cases b <;> simp; omega))
  exact ⟨⟨Nat.find ⟨J, e⟩, Nat.lt_succ_of_le (Nat.find_min' _ e)⟩, Nat.find_spec ⟨J, e⟩,
    (Nat.eq_zero_or_pos _).imp id fun h => Nat.find_min ⟨J, e⟩ (Nat.sub_lt h one_pos)⟩

lemma IsFirstAdmissibleIndex.width_params_exist {j : ℕ} {v : X} (h : IsFirstAdmissibleIndex γ ac j v) :
    2 ^ j * γ ≤ 2 * (γ * (1 + dist_sq_le_of_segment (ac v true)) + dist_sq_le_of_segment (ac v false)) := by
  rcases j with _ | j
  · rw [mul_add γ]; omega
  obtain ⟨b, hb⟩ := not_forall.1 (h.2.resolve_left (by omega))
  cases b <;> simp [pow_succ] at hb ⊢ <;> nlinarith [Nat.zero_le (γ * dist_sq_le_of_segment (ac v true))]

lemma scheme_class_card_mul_le (j : ℕ) :
    dist_sq_le_of_segment (IsFirstAdmissibleIndex γ ac j) * (2 ^ j * γ) ≤ 2 * ∑ v, (γ * (1 + dist_sq_le_of_segment (ac v true)) + dist_sq_le_of_segment (ac v false)) := by
  rw [dist_sq_le_of_segment, card_filter, sum_mul, mul_sum]
  refine sum_le_sum fun u _ => ?_
  split_ifs with hu
  · simpa using hu.width_params_exist
  · simp

lemma active_count_le_of_vertex_at_place {p : Σ j, Pl j} {v : X} (h : vertexAtPlace γ ac Pl p = some v) (b : Bool) :
    dist_sq_le_of_segment (ac v b) ≤ 2 ^ p.1.1 * cond b 1 γ := (select_by_rank_eq_some_iff.1 h).1.1 b

lemma exists_unique_vertex_place (hγ : 1 ≤ γ) (h1 : card PortIndex ≤ 2 ^ J)
    (h3 : ∀ j, 2 * ∑ v, (γ * (1 + dist_sq_le_of_segment (ac v true)) + dist_sq_le_of_segment (ac v false)) ≤ card (Pl j) * (2 ^ j.1 * γ)) (v : X) :
    ∃! p, vertexAtPlace γ ac Pl p = some v := by
  obtain ⟨j, hj⟩ := exists_scheme_class (ac := ac) hγ h1 v
  have hcap : dist_sq_le_of_segment (IsFirstAdmissibleIndex γ ac j) ≤ card (Pl j) :=
    Nat.le_of_mul_le_mul_right ((scheme_class_card_mul_le j).trans (h3 j)) (by positivity)
  refine ⟨⟨j, (Fintype.equivFin _).symm ⟨_, (rank_lt_card hj).trans_le hcap⟩⟩, select_by_rank_eq_some_iff.2 ⟨hj, by simp⟩, ?_⟩
  rintro ⟨i, p⟩ h
  obtain ⟨hi, hp⟩ := select_by_rank_eq_some_iff.1 h
  obtain rfl : i = j := Fin.ext (hi.unique2 hj)
  exact congrArg _ ((Equiv.eq_symm_apply _).2 (Fin.ext hp.symm))

lemma graph_size_routed_port_data {N q σ : ℕ} [Fact (2 ≤ q)] (ac : (R → F) → X → Bool → PortIndex → Prop) (evalCoeffs : (R → F) → X → PortIndex → V → F)
    (ha : ∀ v b j, hasGraphSizeBound q fun κ (_ : Unit) => indicator2 (ac κ v b j)) (hWitness : ∀ v j k, hasGraphSizeBound q fun κ (_ : Unit) => evalCoeffs κ v j k)
    (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)] (hγ : 1 ≤ γ) (h1 : card PortIndex ≤ 2 ^ J) (h2 : ∀ j, card (Pl j) ≤ N)
    (h4 : card X ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q) (h6 : card V ≤ q) (h7 : σ ≤ q) (hMulLe33 : 10 ^ 5 ≤ q)
    (hTwoMulNLePow : 2 * N ≤ 2 ^ σ) (hPowerLowerBound : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    hasGraphSizeBound (N * q ^ 100) fun κ (y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V) =>
      (vertexAtPlace γ (ac κ) Pl y.1).elim 0 fun v => (selectByRank (ac κ v y.2.1) y.2.2.1).elim 0 (evalCoeffs κ v) y.2.2.2 := by
  have hc : ∀ j ≤ J, ∀ b, 2 ^ j * cond b 1 γ < 2 ^ J * γ + 1 := fun j hj b =>
    Nat.lt_succ_of_le (Nat.mul_le_mul (two_pow_mono hj) (by cases b <;> simp [hγ]))
  have hPowLePowMulGamma := Nat.le_mul_of_pos_right (2 ^ J) hγ
  have g1 := hasGraphSizeBound.assembleBits (s := q) (g := fun κ (y : X × PortIndex × (Bool ⊕ Option V)) => y.2.2.elim
    (fun b => indicator2 (ac κ y.1 b y.2.1)) fun o => o.elim 1 (evalCoeffs κ y.1 y.2.1)) (by
      rintro ⟨v, j, b | _ | k⟩
      exacts [ha .., (hasGraphSizeBound.graph_size_of_finite_lookup Empty.elim fun _ => 1).le (by simp; omega) fun _ => rfl, hWitness ..])
  have g2 := g1.comp (hasGraphSizeBound.pi_family fun y : X × Bool => hasGraphSizeBound.valueAtRank (σ := σ) (n := 2 ^ J * γ + 1) (by omega)
    (fun j => (y.1, j, .inl y.2)) fun j k => (y.1, j, .inr k))
  have hBitGraphBound := g2.comp (hasGraphSizeBound.assembleBits (s := 256) (g := fun x (y : X × (Fin (J + 1) ⊕ Bool × Fin (2 ^ J * γ + 1) × V)) =>
    y.2.elim (fun j : Fin (J + 1) => indicator2 ((∀ b, x ((y.1, b), (Fin.mk _ (hc j (by omega) b)), none) = 0) ∧
      (j.1 = 0 ∨ ¬ ∀ b, x ((y.1, b), (Fin.mk _ (hc (j - 1) (by omega) b)), none) = 0)))
      fun z => x ((y.1, z.1), z.2.1, some z.2.2)) (by
    rintro ⟨v, j | z⟩
    · exact hasGraphSizeBound.graph_size_of_finite_lookup (fun z : Bool × Bool => ((v, z.2), cond z.1 (Fin.mk _ (hc j (by omega) z.2))
        (Fin.mk _ (hc (j - 1) (by omega) z.2)), none)) fun x => indicator2 ((∀ b, x (true, b) = 0) ∧
        (j.1 = 0 ∨ ¬ ∀ b, x (false, b) = 0))
    · exact (hasGraphSizeBound.graph_size_of_finite_lookup (fun _ : Unit => _) fun x => x ()).le (by simp) fun _ => rfl))
  have hIndexedGraphBound := hBitGraphBound.comp (hasGraphSizeBound.pi_family fun j : Fin (J + 1) => hasGraphSizeBound.valueAtRank (σ := σ) (n := N) (by omega)
    (fun v => (v, .inl j)) fun v k => (v, .inr k))
  have hSigmaBitGraphBound := hIndexedGraphBound.comp (hasGraphSizeBound.assembleBits fun y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V => hasGraphSizeBound.graph_size_of_finite_lookup
    (fun _ : Unit => (y.1.1, (Fintype.equivFin _ y.1.2).castLE (h2 _), y.2)) fun x => x ())
  refine hSigmaBitGraphBound.le ?_ fun κ => funext fun y => ?_
  · have a1 : J + 1 ≤ q := by have := Nat.lt_two_pow_self (n := J); omega
    have a2 : card (Σ j, Pl j) ≤ N * q ^ 1 := by
      rw [Fintype.card_sigma]
      exact (sum_le_card_nsmul _ _ _ fun j _ => h2 j).trans (by simp; rw [mul_comm]; gcongr)
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_unit]
    have a3 : card PortIndex ≤ q := by omega
    clear g1 g2 hBitGraphBound hIndexedGraphBound hSigmaBitGraphBound
    generalize 2 ^ J * γ + 1 = K, card (Σ j, Pl j) = P at *
    nb
  have e : ∀ v b i, ((selectByRank (ac κ v b) i).elim (0 : Option V → F) (fun j o => o.elim 1 (evalCoeffs κ v j)) none = 0) =
      (dist_sq_le_of_segment (ac κ v b) ≤ i) := fun v b i => by rw [← select_by_rank_eq_none_iff]; cases selectByRank (ac κ v b) i <;> simp
  simp only [selected_value_eq_option_elim, Sum.elim_inl, Sum.elim_inr, indicator_eq_one_eq_prop, e, Fin.val_castLE]
  change (selectByRank (IsFirstAdmissibleIndex γ (ac κ) _) _).elim _ _ = Option.elim (β := _ → F) (selectByRank (IsFirstAdmissibleIndex γ (ac κ) _) _) _ _ _
  cases selectByRank (IsFirstAdmissibleIndex γ (ac κ) _) _
  · rfl
  · simp only [Option.elim_some]; cases selectByRank (ac κ _ _) _ <;> rfl

end
end AuxiliaryTheory.SignedSumProduct.DyadicPortRouting
