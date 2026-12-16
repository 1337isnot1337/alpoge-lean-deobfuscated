/- Reading edition
Encodes torsion indices and bounded integer arrays by digits to compute finite lists of
equations equivalent to all theta row constraints of bounded trace.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.I.IntegerMatrixPairAction
import P.AdditionalResults.P.PadicUnitPredicate
import P.AdditionalResults.A.AlmostAllPrimesIntegral
import P.AdditionalResults.F.FiniteOrbitImpliesAlgebraic
import P.AdditionalResults.R.ResidueMapsOfAlgebraicNumbers
import P.AdditionalResults.L.LevelSquareThetaAdditionLaw
import P.AdditionalResults.A.AlgebraicNumberValuedFamily
import P.AdditionalResults.A.AnalyticThetaArithmeticModel
import P.AdditionalResults.G.GaloisActionOnAbelianVarietyPoints
import P.AdditionalResults.C.ComputableAlgebraicOperations
import P.AdditionalResults.G.GaloisEquivarianceOfThetaCoordinates

set_option linter.unusedSectionVars false
open Module Matrix Transcendence.K Torsion5 AbelianVarietyArithmetic
noncomputable section
namespace diagonalEqualizer.K

namespace PrimcodableFacts

def digit2 (b c j : ℕ) : ℕ := c / b ^ j % b

def highDigit (g r c j i : ℕ) : ℕ := digit2 r (digit2 (r ^ g * r ^ g) c j / r ^ g) i

def lowDigit (g r c j i : ℕ) : ℕ := digit2 r (digit2 (r ^ g * r ^ g) c j % r ^ g) i

def decodeCentered (g t d j i : ℕ) : ℤ := (digit2 (2 * t + 1) (digit2 ((2 * t + 1) ^ g) d j) i : ℤ) - t

def encodedGram (g r l c t d : ℕ) : List (List ℤ) := (List.range g).map fun i => (List.range g).map fun i' =>
  ((List.range l).map fun j => (r * decodeCentered g t d j i + highDigit g r c j i) * (r * decodeCentered g t d j i' + highDigit g r c j i')).sum

def phaseExponent (g r l c t d : ℕ) : ℤ := ((List.range l).map fun j => ((List.range g).map fun i =>
  (highDigit g r c j i + 2 * r * decodeCentered g t d j i) * lowDigit g r c j i).sum).sum

def intPow (ζ : AlgNumbers) (z : ℤ) : AlgNumbers := ζ ^ z.toNat * ζ⁻¹ ^ (-z).toNat

def translateWitt (g : ℕ) (L : List (List ℤ)) : ℕ := ((List.range g).map fun i => (L.getD i []).getD i 0).sum.toNat

def matrixCoefficient (ζ : AlgNumbers) (g r l c t : ℕ) (L : List (List ℤ)) : AlgNumbers :=
  ((List.range (((2 * t + 1) ^ g) ^ l)).map fun d =>
    if encodedGram g r l c t d = L then intPow ζ (phaseExponent g r l c t d) else 0).sum

def relationRow (ζ : AlgNumbers) (g r l N : ℕ) (L : List (List ℤ)) : List (List ℕ × AlgNumbers) :=
  if translateWitt g L ≤ N then (List.range ((r ^ g * r ^ g) ^ l)).map fun c =>
    ((List.range l).map (digit2 (r ^ g * r ^ g) c), matrixCoefficient ζ g r l c (translateWitt g L) L) else []

def allRelationRows (ζ : AlgNumbers) (g r l N : ℕ) : List (List (List ℕ × AlgNumbers)) :=
  (List.range ((r ^ g * r ^ g) ^ l)).flatMap fun c => (List.range (((2 * N + 1) ^ g) ^ l)).map fun d =>
    relationRow ζ g r l N (encodedGram g r l c N d)

section
attribute [local irreducible] Computable
variable {α : Type} [Primcodable α] {g r l c t d j i : α → ℕ} {L : α → List (List ℤ)}

@[fun_prop] theorem computable_digit (a : Computable r) (b : Computable c) (e : Computable j) :
    Computable fun x => digit2 (r x) (c x) (j x) := tailComplementSum.nat_mod2 (tailComplementSum.isBetweenAt_of_affine b (tailComplementSum.pow a e)) a

@[fun_prop] theorem computable_first_residue (a : Computable g) (b : Computable r) (e : Computable c) (f : Computable j)
    (h : Computable i) : Computable fun x => highDigit (g x) (r x) (c x) (j x) (i x) :=
  computable_digit b (tailComplementSum.isBetweenAt_of_affine (computable_digit (tailComplementSum.mul (tailComplementSum.pow b a) (tailComplementSum.pow b a)) e f) (tailComplementSum.pow b a)) h

@[fun_prop] theorem computable_second_residue (a : Computable g) (b : Computable r) (e : Computable c) (f : Computable j)
    (h : Computable i) : Computable fun x => lowDigit (g x) (r x) (c x) (j x) (i x) :=
  computable_digit b (tailComplementSum.nat_mod2 (computable_digit (tailComplementSum.mul (tailComplementSum.pow b a) (tailComplementSum.pow b a)) e f) (tailComplementSum.pow b a)) h

@[fun_prop] theorem computable_centered_digit (a : Computable g) (b : Computable t) (e : Computable d) (f : Computable j)
    (h : Computable i) : Computable fun x => decodeCentered (g x) (t x) (d x) (j x) (i x) := by
  have k : Computable fun x => 2 * t x + 1 := tailComplementSum.add (tailComplementSum.mul (.const 2) b) (.const 1)
  exact tailComplementSum.int_sub (tailComplementSum.natCast (computable_digit k (computable_digit (tailComplementSum.pow k a) e f) h)) (tailComplementSum.natCast b)

@[fun_prop] theorem computable_gram_list (a : Computable g) (b : Computable r) (e : Computable l) (f : Computable c)
    (h : Computable t) (k : Computable d) :
    Computable fun x => encodedGram (g x) (r x) (l x) (c x) (t x) (d x) := by
  unfold encodedGram
  fun_prop

@[fun_prop] theorem computable_phase_exponent (a : Computable g) (b : Computable r) (e : Computable l) (f : Computable c)
    (h : Computable t) (k : Computable d) :
    Computable fun x => phaseExponent (g x) (r x) (l x) (c x) (t x) (d x) := by
  unfold phaseExponent
  fun_prop

@[fun_prop] theorem specOverMap_comp (a : Computable g) (b : Computable L) :
    Computable fun x => translateWitt (g x) (L x) := by
  unfold translateWitt
  fun_prop

variable [Primcodable AlgNumbers] [tailComplementSum.ComputableArith] {ζ : α → AlgNumbers}

@[fun_prop] theorem computable_algebraic_zpow {z : α → ℤ} (a : Computable ζ) (b : Computable z) :
    Computable fun x => intPow (ζ x) (z x) :=
  tailComplementSum.computable_mul9 (tailComplementSum.computable_pow7 a (tailComplementSum.int_to_nat b)) (tailComplementSum.computable_pow7 (tailComplementSum.quotOfSize_inv a) (tailComplementSum.int_to_nat (tailComplementSum.int_neg b)))

@[fun_prop] theorem computable_row_coefficient (z : Computable ζ) (a : Computable g) (b : Computable r) (e : Computable l)
    (f : Computable c) (h : Computable t) (k : Computable L) :
    Computable fun x => matrixCoefficient (ζ x) (g x) (r x) (l x) (c x) (t x) (L x) := by
  have u : Computable fun y : α × ℕ => encodedGram (g y.1) (r y.1) (l y.1) (c y.1) (t y.1) y.2 := by fun_prop
  have v : Computable fun y : α × ℕ => intPow (ζ y.1) (phaseExponent (g y.1) (r y.1) (l y.1) (c y.1) (t y.1) y.2) := by
    fun_prop
  exact tailComplementSum.hQBound9 (tailComplementSum.map (by fun_prop) (tailComplementSum.ite_guard (tailComplementSum.pred_eq u (k.comp .fst)) v (.const 0)))

@[fun_prop] theorem computable_truncated_row (z : Computable ζ) (a : Computable g) (b : Computable r) (e : Computable l)
    (h : Computable t) (k : Computable L) :
    Computable fun x => relationRow (ζ x) (g x) (r x) (l x) (t x) (L x) := by
  have u : Computable fun y : α × ℕ => (List.range (l y.1)).map (digit2 (r y.1 ^ g y.1 * r y.1 ^ g y.1) y.2) :=
    tailComplementSum.map (by fun_prop) (by fun_prop)
  have v : Computable fun y : α × ℕ =>
    matrixCoefficient (ζ y.1) (g y.1) (r y.1) (l y.1) y.2 (translateWitt (g y.1) (L y.1)) (L y.1) := by fun_prop
  exact tailComplementSum.ite_guard (tailComplementSum.pred_nat_le (specOverMap_comp a k) h) (tailComplementSum.map (by fun_prop) (u.pair v)) (.const [])

theorem computable_row_list (z : Computable ζ) (a : Computable g) (b : Computable r) (e : Computable l)
    (h : Computable t) : Computable fun x => allRelationRows (ζ x) (g x) (r x) (l x) (t x) := by
  have u : Computable fun y : (α × ℕ) × ℕ => relationRow (ζ y.1.1) (g y.1.1) (r y.1.1) (l y.1.1) (t y.1.1)
    (encodedGram (g y.1.1) (r y.1.1) (l y.1.1) y.1.2 (t y.1.1) y.2) := by fun_prop
  exact tailComplementSum.list_flat_map (by fun_prop) (tailComplementSum.map (by fun_prop) u)

end

theorem map_range_eq_ofFn {β : Type} {n : ℕ} {f : Fin n → β} {h : ℕ → β} (e : ∀ i : Fin n, h i = f i) :
    (List.range n).map h = List.ofFn f :=
  List.ext_getElem (by simp) fun i a _ => by simpa using e ⟨i, by simpa using a⟩

theorem sum_map_range_eq_sum_fin {β : Type} [AddCommMonoid β] {n : ℕ} {f : Fin n → β} {h : ℕ → β}
    (e : ∀ i : Fin n, h i = f i) : ((List.range n).map h).sum = ∑ i, f i := by
  rw [map_range_eq_ofFn e, List.sum_ofFn]

variable {g r l t : ℕ}

def decodeIndexEquiv (g r l : ℕ) : Fin ((r ^ g * r ^ g) ^ l) ≃ (Fin l → LayeredIndex (Fin g) r) :=
  finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => (clampIndex g r).symm)

theorem decode_index_digits (c : Fin ((r ^ g * r ^ g) ^ l)) (j : Fin l) :
    digit2 (r ^ g * r ^ g) c j = clampIndex g r (decodeIndexEquiv g r l c j) ∧
      ∀ i : Fin g, highDigit g r c j i = (decodeIndexEquiv g r l c j).1 i ∧ lowDigit g r c j i = (decodeIndexEquiv g r l c j).2 i := by
  refine ⟨by simp [decodeIndexEquiv, digit2], fun i => ⟨rfl, rfl⟩⟩

def decodeShift (g t l : ℕ) (d : Fin (((2 * t + 1) ^ g) ^ l)) (j : Fin l) (i : Fin g) : ℤ := decodeCentered g t d j i

def intBox (g l : ℕ) (t : ℤ) : Finset (Fin l → Fin g → ℤ) :=
  Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin g => Finset.Icc (-t) t

theorem decode_box_injective_and_range : Function.Injective (decodeShift g t l) ∧ ∀ f, f ∈ intBox g l t ↔ ∃ d, decodeShift g t l d = f := by
  let E : Fin (((2 * t + 1) ^ g) ^ l) ≃ (Fin l → Fin g → Fin (2 * t + 1)) :=
    finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => finFunctionFinEquiv.symm)
  have e (d j i) : decodeShift g t l d j i = (E d j i : ℤ) - t := rfl
  refine ⟨fun d d' h => E.injective (funext fun j => funext fun i => Fin.ext ?_), fun f => ⟨fun m => ?_, ?_⟩⟩
  · have := congrFun (congrFun h j) i
    rw [e, e] at this
    omega
  · simp only [intBox, Fintype.mem_piFinset, Finset.mem_Icc] at m
    refine ⟨E.symm fun j i => ⟨(f j i + t).toNat, by have := m j i; omega⟩, funext fun j => funext fun i => ?_⟩
    rw [e, E.apply_symm_apply]
    have := m j i
    dsimp only
    omega
  · rintro ⟨d, rfl⟩
    simp only [intBox, Fintype.mem_piFinset, Finset.mem_Icc, e]
    intro j i
    have := (E d j i).2
    omega

def matrixToList (M : Fin g → Fin g → ℤ) : List (List ℤ) := List.ofFn fun i => List.ofFn (M i)

theorem matrix_to_list_injective : Function.Injective (matrixToList (g := g)) := fun _ _ h =>
  funext fun i => List.ofFn_injective (congrFun (List.ofFn_injective h) i)

theorem list_trace_eq_matrix_trace (M : Fin g → Fin g → ℤ) : translateWitt g (matrixToList M) = (∑ i, M i i).toNat :=
  congrArg Int.toNat (sum_map_range_eq_sum_fin fun i => by simp [matrixToList])

theorem encodedGram_eq (c : Fin ((r ^ g * r ^ g) ^ l)) (d : Fin (((2 * t + 1) ^ g) ^ l)) :
    encodedGram g r l c t d = matrixToList (shiftedGramEntry (decodeIndexEquiv g r l c) (decodeShift g t l d)) :=
  map_range_eq_ofFn fun i => map_range_eq_ofFn fun i' => sum_map_range_eq_sum_fin fun j => by
    rw [((decode_index_digits c j).2 i).1, ((decode_index_digits c j).2 i').1]
    rfl

variable {k : Type} [Field k] (e : AlgNumbers →+* k) (ζ : AlgNumbers)

theorem map_algebraic_zpow (z : ℤ) : e (intPow ζ z) = e ζ ^ z := by
  rw [intPow, map_mul, map_pow, map_pow, map_inv₀]
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg <;> simp

theorem rowCoefficient_eq_row (c : Fin ((r ^ g * r ^ g) ^ l)) {M : Fin g → Fin g → ℤ} (h : ∑ i, M i i = t) :
    e (matrixCoefficient ζ g r l c t (matrixToList M)) = row (decodeIndexEquiv g r l c) (e ζ) M := by
  rw [row, h, Finset.sum_filter, matrixCoefficient, sum_map_range_eq_sum_fin (f := fun d => _) fun _ => rfl, map_sum]
  refine Finset.sum_bij (fun d _ => decodeShift g t l d) (fun d _ => (decode_box_injective_and_range.2 _).2 ⟨d, rfl⟩)
    (fun _ _ _ _ h => decode_box_injective_and_range.1 h) (fun f m => ((decode_box_injective_and_range.2 f).1 m).imp fun d h => ⟨Finset.mem_univ _, h⟩)
    fun d _ => ?_
  rw [encodedGram_eq, apply_ite e, map_zero, map_algebraic_zpow]
  refine if_congr matrix_to_list_injective.eq_iff (congrArg (e ζ ^ ·) ?_) rfl
  exact sum_map_range_eq_sum_fin fun j => sum_map_range_eq_sum_fin fun i => by
    rw [((decode_index_digits c j).2 i).1, ((decode_index_digits c j).2 i).2]
    rfl

theorem relationRow_sum_eq_zero_iff (N : ℕ) (x : List ℕ → k) {M : Fin g → Fin g → ℤ} (h : 0 ≤ ∑ i, M i i) :
    ((relationRow ζ g r l N (matrixToList M)).map fun t => x t.1 * e t.2).sum = 0 ↔ ((∑ i, M i i).toNat ≤ N →
      ∑ m : Fin l → LayeredIndex (Fin g) r, x (List.ofFn fun j => clampIndex g r (m j)) * row m (e ζ) M = 0) := by
  rw [relationRow, list_trace_eq_matrix_trace]
  split_ifs with c
  · rw [List.map_map, ← (decodeIndexEquiv g r l).sum_comp, imp_iff_right c]
    refine Eq.congr_left (sum_map_range_eq_sum_fin fun c => ?_)
    rw [← rowCoefficient_eq_row e ζ c (Int.toNat_of_nonneg h).symm, ← map_range_eq_ofFn fun j => (decode_index_digits c j).1]
    rfl
  · simp [c]

theorem gram_trace_nonneg (m : Fin l → LayeredIndex (Fin g) r) (f : Fin l → Fin g → ℤ) : 0 ≤ ∑ i, shiftedGramEntry m f i i :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

end PrimcodableFacts

open PrimcodableFacts in
theorem exists_computable_row_equations [Primcodable AlgNumbers] [tailComplementSum.ComputableArith] :
    ∃ A : (AlgNumbers × ℕ × ℕ) × ℕ × ℕ → List (List (List ℕ × AlgNumbers)), Computable A ∧
      ∀ (ζ : AlgNumbers) (g r l N : ℕ) (k : Type) [Field k] (e : AlgNumbers →+* k) (x : List ℕ → k),
        (∀ w ∈ A ((ζ, g, r), l, N), (w.map fun t => x t.1 * e t.2).sum = 0) ↔
        ∀ M : Fin g → Fin g → ℤ, (∑ i, M i i).toNat ≤ N →
          ∑ m : Fin l → LayeredIndex (Fin g) r, x (List.ofFn fun j => clampIndex g r (m j)) * row m (e ζ) M = 0 := by
  refine ⟨fun p => allRelationRows p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2, computable_row_list (tailComplementSum.toPaired .fst) (tailComplementSum.toPaired (tailComplementSum.snd .fst))
    (tailComplementSum.snd (tailComplementSum.snd .fst)) (tailComplementSum.toPaired .snd) (tailComplementSum.snd .snd), fun ζ g r l N k _ e x => ?_⟩
  simp only [allRelationRows, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨fun h M b => ?_, ?_⟩
  · by_contra n
    obtain ⟨m, -, n'⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
    obtain ⟨f, u, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul n')
    obtain ⟨u, rfl⟩ := Finset.mem_filter.1 u
    obtain ⟨c, rfl⟩ := (decodeIndexEquiv g r l).surjective m
    obtain ⟨d, rfl⟩ := ((decode_box_injective_and_range (t := N)).2 f).1 (by
      simp only [intBox, Fintype.mem_piFinset, Finset.mem_Icc] at u ⊢
      intro j i
      have := u j i
      omega)
    exact n ((relationRow_sum_eq_zero_iff e ζ N x (gram_trace_nonneg _ _)).1 (h _ ⟨c, c.2, d, d.2, by rw [encodedGram_eq]⟩) b)
  · rintro h _ ⟨c, a, d, b, rfl⟩
    rw [encodedGram_eq ⟨c, a⟩ ⟨d, b⟩]
    exact (relationRow_sum_eq_zero_iff e ζ N x (gram_trace_nonneg _ _)).2 (h _)

end diagonalEqualizer.K

end
