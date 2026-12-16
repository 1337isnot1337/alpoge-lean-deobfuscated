/- Reading edition
Assembles a gadget tensor from sign-encoded monomials and role covers, bounding its cost
and norm, and shows that summing over auxiliary variables recovers a product of signed
monomial sums.
-/

module
public import P.Auxiliary.S.SignedMonomialBinaryEncoding
public import P.Auxiliary.N.NormRankToolkitForLineFamilies

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.MonomialEncoding
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
noncomputable section

def signOf (a b : F) : SignType := if a = 1 then (if b = 1 then -1 else 1) else 0
def centeredMatrixOfCode (s : SignType) : Fin 2 → F := ![if s = 0 then 0 else 1, if s = -1 then 1 else 0]

lemma signDecode_encode (s : SignType) : signOf (centeredMatrixOfCode s 0) (centeredMatrixOfCode s 1) = s := by
  cases s <;> simp [signOf, centeredMatrixOfCode]

section IndexFamilies
variable {J ExtraIndex Q N : Type}

structure IsRoleCover (role : Q × N → J ⊕ ExtraIndex) : Prop where
  joinShiftedUnit : ∀ j, ∃ p, role p = .inl j
  of_has_mono : ∀ q t, ∃ n, role (q, n) = .inr t

lemma exists_roleCover [Fintype J] [Fintype ExtraIndex] [Fintype Q] [Fintype N] [Nonempty ExtraIndex] {n : ℕ}
    (h1 : card J ≤ card Q * n) (h2 : card ExtraIndex + n ≤ card N) : ∃ role : Q × N → J ⊕ ExtraIndex, IsRoleCover role := by
  obtain ⟨a⟩ : Nonempty (J ↪ Q × Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_prod] using h1)
  obtain ⟨b⟩ : Nonempty (ExtraIndex ⊕ Fin n ↪ N) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_sum] using h2)
  obtain ⟨t₀⟩ := ‹Nonempty ExtraIndex›
  refine ⟨fun p => Function.extend b
    (Sum.elim Sum.inr fun r => Function.extend a Sum.inl (fun _ => .inr t₀) (p.1, r)) (fun _ => .inr t₀) p.2,
    fun j => ⟨((a j).1, b (.inr (a j).2)), ?_⟩, fun q t => ⟨b (.inl t), ?_⟩⟩ <;>
  simp [b.injective.extend_apply, a.injective.extend_apply]

variable {CodeBit Kv : Type} {role : Q × N → J ⊕ (CodeBit → F)}

def nodeTag (role : Q × N → J ⊕ (CodeBit → F)) (tb : (CodeBit → F) → Kv → F) (tag : J → CodeBit → F) (val : J → Kv → F)
    (p : Q × N × (CodeBit ⊕ Kv)) : F :=
  (role (p.1, p.2.1)).elim (fun j => Sum.elim (tag j) (val j) p.2.2) fun t => Sum.elim t (tb t) p.2.2

lemma prod_deduction_nodeTag [Fintype J] [Fintype Q] (h : IsRoleCover role) (tb : (CodeBit → F) → Kv → F) (tag : J → CodeBit → F)
    (val : J → Kv → F) : ∏ q, Deduction2 (fun p => nodeTag role tb tag val (q, p)) = ∏ j, indicator2 (val j = tb (tag j)) := by
  simp only [Deduction2, prod_boolIndicator]
  refine bool_indicator_congr ⟨fun hc j => ?_, fun hWitness q n n' ht k => ?_⟩
  · obtain ⟨⟨q, n⟩, hn⟩ := h.joinShiftedUnit j
    obtain ⟨n', hn'⟩ := h.of_has_mono q (tag j)
    exact funext (by simpa [nodeTag, hn, hn'] using hc q n n' (fun k => by simp [nodeTag, hn, hn']))
  · have key : ∀ m, (fun k => nodeTag role tb tag val (q, m, .inr k)) =
        tb fun k => nodeTag role tb tag val (q, m, .inl k) := by
      intro m
      cases hr : role (q, m) <;> simp [nodeTag, hr, hWitness]
    simpa using congrFun (key n) k ▸ congrFun (key n') k ▸ congrArg (tb · k) (funext ht)

lemma dependsOnOneCoord_nodeTag {ι : Type} [Nonempty ι] (tb : (CodeBit → F) → Kv → F) {tag : (ι → F) → J → CodeBit → F}
    {val : (ι → F) → J → Kv → F} (h1 : ∀ j k, DependsOnOneCoord (tag · j k)) (h2 : ∀ j k, DependsOnOneCoord (val · j k)) (p : Q × N × (CodeBit ⊕ Kv)) :
    DependsOnOneCoord fun x => nodeTag role tb (tag x) (val x) p := by
  obtain ⟨q, n, k⟩ := p
  simp only [nodeTag]
  rcases role (q, n) with j | t <;> rcases k with k | k
  · exact h1 j k
  · exact h2 j k
  · exact DependsOnOneCoord.const _
  · exact DependsOnOneCoord.const _
end IndexFamilies

section combinedTensor
variable {J GateInput CodeBit : Type} [Fintype J] {i d : ℕ}

abbrev AuxiliaryBitIndex (J : Type) (i d : ℕ) := Unit ⊕ J × (ComplexSubfield i d ⊕ Fin 2)

def signedEncodedMonomial (u : ComplexSubfield i d ⊕ Fin 2 → F) : LaurentPoly := encodedMonomial (fun a => u (.inl a)) * (signOf (u (.inr 0)) (u (.inr 1)) : LaurentPoly)

def combinedTensor (y : (J × GateInput) ⊕ AuxiliaryBitIndex J i d → F) : LaurentPoly :=
  indicator2 (y (.inr (.inl ())) = 0) * ∏ j, signedEncodedMonomial fun a => y (.inr (.inr (j, a)))

lemma combined_tensor_cost [V : Val] (hV : ∀ j ≤ i, V.Has2 j (centeredExponent d)) :
    hasSizeBound (1 + card J * ((i + 1) * 1 + 1)) (combinedTensor (J := J) (GateInput := GateInput) (i := i) (d := d)) := by
  have : Nonempty ((J × GateInput) ⊕ AuxiliaryBitIndex J i d) := ⟨.inr (.inl ())⟩
  have hw : ∀ j : J, hasSizeBound ((i + 1) * 1 + 1) fun y : (J × GateInput) ⊕ AuxiliaryBitIndex J i d → F =>
      signedEncodedMonomial fun a => y (.inr (.inr (j, a))) := by
    intro j
    have h1 := prod_uniform (J := Fin (i + 1)) (s := 1) fun j' : Fin (i + 1) =>
      hasSizeBound.of_has_mono (ι := (J × GateInput) ⊕ AuxiliaryBitIndex J i d) (hV j' (Nat.lt_succ_iff.mp j'.isLt))
        (g := fun x t => x (.inr (.inr (j, .inl (j', t))))) fun t => DependsOnOneCoord.coord3 _
    have h2 := hasSizeBound.val (DependsOnOneCoord.coord3 (ι := (J × GateInput) ⊕ AuxiliaryBitIndex J i d) (.inr (.inr (j, .inr 0))))
      (DependsOnOneCoord.coord3 (.inr (.inr (j, .inr 1)))) (DependsOnOneCoord.coord3 (.inr (.inr (j, .inr 1)))) fun a b _ => (signOf a b : LaurentPoly)
    rw [Fintype.card_fin] at h1
    exact (hasSizeBound.mul h1 h2).mono le_rfl fun y => rfl
  have h0 := hasSizeBound.one2 (DependsOnOneCoord.coord3 (ι := (J × GateInput) ⊕ AuxiliaryBitIndex J i d) (.inr (.inl ()))) (DependsOnOneCoord.coord3 (.inr (.inl ())))
    (DependsOnOneCoord.coord3 (.inr (.inl ()))) fun a _ _ => a = 0
  exact (hasSizeBound.mul h0 (prod_uniform hw)).mono le_rfl fun y => rfl

lemma normFromZero_combinedTensor_le {D : ℕ} (hD : 2 ^ d ≤ D) (y : (J × GateInput) ⊕ AuxiliaryBitIndex J i d → F) :
    norm2 D (combinedTensor y) ≤ 2 ^ (card J * (i + 1)) := by
  rw [← zero_add (card J * (i + 1))]
  exact LayeredLineFamily.norm_mul_le_pow_add (LayeredLineFamily.norm_sign_le_pow_two (IsSign.indicator2 _))
    (LayeredLineFamily.norm_prod_le_pow_two fun j => LayeredLineFamily.norm_mul_sign_le_pow_two (normFromZero_encodedMonomial_le hD _) (IsSign.coe _))

lemma varsInRange_combinedTensor (y : (J × GateInput) ⊕ AuxiliaryBitIndex J i d → F) : VarsInRange 0 (i + 1) (combinedTensor y) := by
  exact (IsSign.indicator2 _).varsInRange.mul (VarsInRange.abelianProd fun j _ => (varsInRange_encodedMonomial _).mul (IsSign.coe _).varsInRange)

def encodeGateInput (e : GateInput ⊕ ComplexSubfield i d ↪ CodeBit) (y : (J × GateInput) ⊕ AuxiliaryBitIndex J i d → F) (j : J) : CodeBit → F :=
  Function.extend e (Sum.elim (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) 0

def selectorValue (e : GateInput ⊕ ComplexSubfield i d ↪ CodeBit) (β : (GateInput → F) → (ComplexSubfield i d → F) → SignType) (t : CodeBit → F) : Fin 2 → F :=
  centeredMatrixOfCode (β (fun k => t (e (.inl k))) fun a => t (e (.inr a)))

omit [Fintype J] in
lemma dependsOnOneCoord_laurentRepresentative (e : GateInput ⊕ ComplexSubfield i d ↪ CodeBit) (j : J) (k : CodeBit) : DependsOnOneCoord (encodeGateInput e · j k) := by
  by_cases hk : ∃ w, e w = k
  · obtain ⟨w, rfl⟩ := hk
    simp only [encodeGateInput, e.injective.extend_apply]
    rcases w with w | a
    · exact DependsOnOneCoord.coord3 (Sum.inl (j, w))
    · exact DependsOnOneCoord.coord3 (ι := (J × GateInput) ⊕ AuxiliaryBitIndex J i d) (Sum.inr (Sum.inr (j, Sum.inl a)))
  · have : Nonempty ((J × GateInput) ⊕ AuxiliaryBitIndex J i d) := ⟨.inr (.inl ())⟩
    simp only [encodeGateInput, Function.extend_apply' _ _ _ hk, Pi.zero_apply]
    exact DependsOnOneCoord.const 0

omit [Fintype J] in
lemma optionKernel_laurentRepresentative (e : GateInput ⊕ ComplexSubfield i d ↪ CodeBit) (β : (GateInput → F) → (ComplexSubfield i d → F) → SignType)
    (y : (J × GateInput) ⊕ AuxiliaryBitIndex J i d → F) (j : J) :
    selectorValue e β (encodeGateInput e y j) = centeredMatrixOfCode (β (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) := by
  simp [selectorValue, encodeGateInput, e.injective.extend_apply]

lemma sum_signedMonomial_eq (β : (ComplexSubfield i d → F) → SignType) :
    ∑ u : ComplexSubfield i d ⊕ Fin 2 → F, signedEncodedMonomial u * indicator2 ((fun k => u (.inr k)) = centeredMatrixOfCode (β fun a => u (.inl a))) =
      ∑ φ, encodedMonomial φ * (β φ : LaurentPoly) := by
  rw [sum_sum_type_fun]
  refine Finset.sum_congr rfl fun φ _ => ?_
  simp only [signedEncodedMonomial, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_congr rfl fun v _ => mul_comm _ _, sum_indicator_eq_mul_right, signDecode_encode]

variable {Q N : Type} [Fintype Q] {role : Q × N → J ⊕ (CodeBit → F)}

def combinedNodeTag (role : Q × N → J ⊕ (CodeBit → F)) (e : GateInput ⊕ ComplexSubfield i d ↪ CodeBit) (β : (GateInput → F) → (ComplexSubfield i d → F) → SignType)
    (y : (J × GateInput) ⊕ AuxiliaryBitIndex J i d → F) : Q × N × (CodeBit ⊕ Fin 2) → F :=
  nodeTag role (selectorValue e β) (encodeGateInput e y) fun j k => y (.inr (.inr (j, .inr k)))

lemma sum_combinedTensor_deduction (h : IsRoleCover role) (e : GateInput ⊕ ComplexSubfield i d ↪ CodeBit) (β : (GateInput → F) → (ComplexSubfield i d → F) → SignType) (x : J × GateInput → F) :
    ∑ u : AuxiliaryBitIndex J i d → F, combinedTensor (Sum.elim x u) * ∏ q, Deduction2 (fun p => combinedNodeTag role e β (Sum.elim x u) (q, p)) =
      ∏ j, ∑ φ, encodedMonomial φ * (β (fun k => x (j, k)) φ : LaurentPoly) := by
  have hc : ∀ y : (J × GateInput) ⊕ AuxiliaryBitIndex J i d → F, ∏ q, Deduction2 (fun p => combinedNodeTag role e β y (q, p)) =
      ∏ j, indicator2 ((fun k => y (.inr (.inr (j, .inr k)))) =
        centeredMatrixOfCode (β (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a))))) := by
    intro y
    simp only [combinedNodeTag]
    rw [prod_deduction_nodeTag h]
    simp only [optionKernel_laurentRepresentative]
  let G : J → (ComplexSubfield i d ⊕ Fin 2 → F) → LaurentPoly := fun j v =>
    signedEncodedMonomial v * indicator2 ((fun k => v (.inr k)) = centeredMatrixOfCode (β (fun k => x (j, k)) fun a => v (.inl a)))
  have key : ∑ w : J × (ComplexSubfield i d ⊕ Fin 2) → F, ∏ j, G j (fun a => w (j, a)) =
      ∏ j, ∑ φ, encodedMonomial φ * (β (fun k => x (j, k)) φ : LaurentPoly) := by
    rw [sum_uncurry (f := fun w => ∏ j, G j (w j)), sum_prod_pi]
    exact Finset.prod_congr rfl fun j _ => sum_signedMonomial_eq _
  have hs : ∑ s : Unit → F, (indicator2 (s () = 0) : LaurentPoly) = 1 := by
    rw [sum_indicator_unique (Q := fun s : Unit → F => s () = 0) (p := True) (fun _ _ => trivial) fun _ => ⟨fun _ => 0, rfl, fun s hs => funext fun _ => hs⟩,
      boolIndicator_true]
  rw [sum_sum_type_fun (U := Unit) (U' := J × (ComplexSubfield i d ⊕ Fin 2)), ← key]
  calc _ = ∑ s : Unit → F, (indicator2 (s () = 0) : LaurentPoly) *
        ∑ w : J × (ComplexSubfield i d ⊕ Fin 2) → F, ∏ j, G j (fun a => w (j, a)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [hc]
        simp only [combinedTensor, G, Sum.elim_inl, Sum.elim_inr, Finset.prod_mul_distrib, mul_assoc]
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
end combinedTensor

lemma width_params_exist {k n W : ℕ} (hk : 3 ≤ k) (h : 2 * n ≤ W * 2 ^ (2 * k)) :
    n ≤ W * 2 ^ (2 * k - 1) ∧ 2 ^ (k - 2) + 2 ^ (2 * k - 1) ≤ 2 ^ (2 * k) := by
  have e : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by rw [← pow_succ']; congr 1; omega
  have hp : 2 ^ (k - 2) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [e] at h ⊢
  generalize 2 ^ (2 * k - 1) = P at h hp ⊢
  rw [mul_left_comm] at h
  generalize W * P = R at h ⊢
  constructor <;> omega

theorem pre [V : Val] {Frame2 : Frame} {T i c h D₁ m d k W : ℕ} {J GateInput : Type} [Fintype J] [Fintype GateInput]
    {E : (GateInput → F) → LaurentPoly} (hE : ∀ x, norm2 D₁ (E x) ≤ 2 ^ m ∧ VarsInRange 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d)
    (h2 : 2 ^ d ≤ Frame2.D) (hV : ∀ j ≤ i, V.Has2 j (centeredExponent d)) (h3 : card GateInput + (i + 1) * (d + 1) + 3 ≤ k)
    (h4 : 2 * card J ≤ W * 2 ^ (2 * k)) (hF : Frame2.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + Frame2.s ≤ h) :
    FrameReduction Frame2 i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (prodGates (T := T) (J := J) E)
      (deductionProduct (Q := Fin W) (J := Fin (2 ^ (2 * k))) (CodeBit := Fin (k - 2)) (Kv := Fin 2)) := by
  choose β hβ using fun x => exists_signed_monomial_representation h0 (hE x).1 (hE x).2 h1
  have hk : 3 ≤ k := by omega
  have hik : i + 1 ≤ (i + 1) * (d + 1) := Nat.le_mul_of_pos_right _ d.succ_pos
  obtain ⟨e⟩ : Nonempty (GateInput ⊕ ComplexSubfield i d ↪ Fin (k - 2)) := Function.Embedding.nonempty_of_card_le
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)
  obtain ⟨hr1, hrSecond⟩ := width_params_exist hk h4
  obtain ⟨role, hRole⟩ := exists_roleCover (J := J) (Q := Fin W) (N := Fin (2 ^ (2 * k))) (ExtraIndex := Fin (k - 2) → F)
    (n := 2 ^ (2 * k - 1)) (by simpa using hr1) (by simpa [Fintype.card_fun, ZMod.card] using hrSecond)
  have : Nonempty ((J × GateInput) ⊕ AuxiliaryBitIndex J i d) := ⟨.inr (.inl ())⟩
  have hS : card (AuxiliaryBitIndex J i d) ≤ card J * k + 1 := by
    simp only [AuxiliaryBitIndex, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul (le_refl (card J)) (show (i + 1) * (d + 1) + 2 ≤ k by omega)
    omega
  have hL : ∀ y : BinaryVector T → (J × GateInput) ⊕ AuxiliaryBitIndex J i d → F,
      norm2 Frame2.D (∏ g, combinedTensor (y g)) ≤ 2 ^ (card J * k * 2 ^ T) ∧ VarsInRange 0 (i + 1) (∏ g, combinedTensor (y g)) := fun y =>
    ⟨LayeredLineFamily.norm_pow_two_mono (LayeredLineFamily.norm_prod_le_pow_two fun g => normFromZero_combinedTensor_le h2 (y g)) (by
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
      rw [mul_comm]
      exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) le_rfl), VarsInRange.abelianProd fun g _ => varsInRange_combinedTensor _⟩
  have hWitness : ∀ z : BinaryVector T → J × GateInput → F, ∑ u : BinaryVector T → AuxiliaryBitIndex J i d → F, (∏ g, combinedTensor (Sum.elim (z g) (u g))) *
      deductionProduct (T := T) (fun g => combinedNodeTag role e β (Sum.elim (z g) (u g))) =
      ∏ g, ∏ j, ∑ φ, encodedMonomial φ * (β (fun k => z g (j, k)) φ : LaurentPoly) := by
    intro z
    simp only [deductionProduct, ← Finset.prod_mul_distrib]
    rw [sum_prod_pi (fun g (u : AuxiliaryBitIndex J i d → F) =>
      combinedTensor (Sum.elim (z g) u) * ∏ q, Deduction2 fun p => combinedNodeTag role e β (Sum.elim (z g) u) (q, p))]
    exact Finset.prod_congr rfl fun g _ => sum_combinedTensor_deduction hRole e β (z g)
  refine ⟨AuxiliaryBitIndex J i d, inferInstance, fun y => ∏ g, combinedTensor (y g), fun y => combinedNodeTag role e β y, hS,
    (hasFamilySizeWithAdvice.compare_of_coordinate_dependence (I := Unit) (T := T) (combined_tensor_cost (J := J) (GateInput := GateInput) hV)).mono ?_ le_rfl fun _ _ => rfl, hL,
    fun p => dependsOnOneCoord_nodeTag (role := role) (tag := fun y => encodeGateInput e y) (val := fun y j k => y (.inr (.inr (j, .inr k))))
      (selectorValue e β) (fun j k => dependsOnOneCoord_laurentRepresentative e j k) (fun j k => DependsOnOneCoord.coord3 _) p, fun h' => ?_⟩
  · have := Nat.mul_le_mul (le_refl (card J)) (show (i + 1) * 1 + 1 ≤ k by omega)
    show 1 + card J * ((i + 1) * 1 + 1) ≤ 10 * (card J * k + 1)
    omega
  refine kernelApprox.step_of_flat_evaluation (m := 2 * (card J * k + 1) * 2 ^ T) hF (fun z _ _ => ?_) (fun z _ _ => ?_) (fun z _ _ => ?_) hc
  · beta_reduce
    rw [hWitness z]
    exact AgreesOffVar.abelianProd fun g _ => AgreesOffVar.abelianProd fun j _ => hβ _
  · exact VarsInRange.sum2 fun u _ => (VarsInRange.abelianProd fun g _ => varsInRange_combinedTensor _).mul
      (IsSign.abelianProd fun g => IsSign.abelianProd fun q => IsSign.indicator2 _).varsInRange
  · refine LayeredLineFamily.norm_pow_two_mono (LayeredLineFamily.norm_sum_le_pow_two (a := (card J * k + 1) * 2 ^ T) ?_ fun u =>
      LayeredLineFamily.norm_mul_sign_le_pow_two (hL _).1 (IsSign.abelianProd fun g => IsSign.abelianProd fun q => IsSign.indicator2 _))
      (by generalize Fintype.card J * k = X; generalize 2 ^ T = P; nlinarith)
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hS le_rfl)

end
end AuxiliaryTheory.SignedSumProduct.MonomialEncoding
