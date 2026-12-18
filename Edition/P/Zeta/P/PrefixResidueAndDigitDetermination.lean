/- Reading edition
Establishes congruence and recursion identities for signed cascade digits,
characterizing equality of modular residues via divisibility and proving mutual
determination between prime-power prefix residues and sequences of low-order digits given
the base inputs. The name `upper_companion` is the prefix residue. It is no companion.
The names `Construction3`, `baseVal3`, `Local2` and `WeightedSupportSystem` are shared.
The last states no weight and no support condition in this module.
-/

module

public import P.Zeta.C.CascadeBasicArithmeticAndDigitBounds

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ZetaTheory.Local2.ModularCascade.WeightedSupportSystem

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.Local2.ModularCascade

variable {S : ScaleConditions} {D : Type} [Fintype D] [DecidableEq D] (L : Construction3 S D)

theorem digit_congr_mod (P j : ℕ) (a T T' : ℤ) (h : T % P = T' % P) : digitValue P j a T = digitValue P j a T' := by
  have h' : T ≡ T' [ZMOD P] := h
  unfold digitValue
  split_ifs
  · rw [(h'.add_right (a % P)).eq]
  · rw [(h'.sub_left (a % P)).eq]

theorem P_mul_T_succ_eq_sub_digit (j : ℕ) (ω : SampleDomain) (c : D) :
    (S.P : ℤ) * L.T (j + 1) ω c = L.T j ω c - digitValue S.P j (L.baseVal3 j ω c) (L.T j ω c) := by
  have hd : (S.P : ℤ) ∣ L.T j ω c - digitValue S.P j (L.baseVal3 j ω c) (L.T j ω c) := by
    refine Int.dvd_of_emod_eq_zero ?_
    rw [Int.sub_emod, DigitParameters.digit_emod_eq, sub_self, Int.zero_emod]
  simp only [Construction3.T]
  exact Int.mul_ediv_cancel' hd

theorem T_zero_sub_eq_pow_mul_T_sub (ω ω' : SampleDomain) (c : D) (i : ℕ)
    (h : ∀ l < i, digitValue S.P l (L.baseVal3 l ω c) (L.T l ω c) = digitValue S.P l (L.baseVal3 l ω' c) (L.T l ω' c)) :
    L.T 0 ω c - L.T 0 ω' c = (S.P : ℤ) ^ i * (L.T i ω c - L.T i ω' c) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e1 := P_mul_T_succ_eq_sub_digit L i ω c
    have e2 := P_mul_T_succ_eq_sub_digit L i ω' c
    rw [h i (by omega)] at e1
    rw [ih (fun l hl => h l (by omega))]
    linear_combination (-(S.P : ℤ) ^ i) * e1 + (S.P : ℤ) ^ i * e2

theorem reduction_eq_iff_congruent (k : ℕ) (ω ω' : SampleDomain) (c : D) :
    L.upper_companion k ω c = L.upper_companion k ω' c ↔ (S.P : ℤ) ^ k ∣ L.T 0 ω' c - L.T 0 ω c := by
  have e : ∀ omegaMix : SampleDomain, L.upper_companion k omegaMix c = ((L.T 0 omegaMix c : ℤ) : ZMod (S.P ^ k)) := fun omegaMix => by
    simp [Construction3.upper_companion, castMod, Construction3.T]
  rw [e, e, ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_pow]

theorem delta_eq_iff_T_emod_eq (l : ℕ) (ω ω' : SampleDomain) (c : D) (ha : L.baseVal3 l ω c = L.baseVal3 l ω' c) :
    L.δ l ω c = L.δ l ω' c ↔ L.T l ω c % S.P = L.T l ω' c % S.P := by
  have hs : alternatingSign l * alternatingSign l = 1 := by
    unfold alternatingSign
    rw [← mul_pow]
    norm_num
  simp only [Construction3.δ, ha]
  rw [ZMod.intCast_eq_intCast_iff']
  constructor
  · intro h
    have h1 := (Int.ModEq.add_left_cancel' (L.baseVal3 l ω' c) h).mul_left (alternatingSign l)
    rw [← mul_assoc, ← mul_assoc, hs, one_mul, one_mul] at h1
    exact h1
  · intro h
    exact ((show L.T l ω c ≡ L.T l ω' c [ZMOD S.P] from h).mul_left (alternatingSign l)).add_left (L.baseVal3 l ω' c)

theorem prefixMod_determinedBy_delta (j : ℕ) (hj : j < S.r) :
    determinedBy (fun ω => (L.upper_companion (j + 1) ω, L.V ω, L.A ω))
      (fun ω => ((fun i : Fin (j + 1) => L.δ i ω), L.V ω, L.A ω)) := by
  intro ω ω' h
  simp only [Prod.mk.injEq] at h ⊢
  obtain ⟨hδ, hV, hA⟩ := h
  refine ⟨?_, hV, hA⟩
  funext c
  have ha : ∀ l, L.baseVal3 l ω c = L.baseVal3 l ω' c := fun l => by simp only [Construction3.baseVal3, hV, hA]
  have hT : ∀ l ≤ j, L.T l ω c % S.P = L.T l ω' c % S.P := fun l hl =>
    (delta_eq_iff_T_emod_eq L l ω ω' c (ha l)).1 (congrFun (congrFun hδ ⟨l, by omega⟩) c)
  have hDigitsAgree : ∀ l < j + 1,
      digitValue S.P l (L.baseVal3 l ω' c) (L.T l ω' c) = digitValue S.P l (L.baseVal3 l ω c) (L.T l ω c) := by
    intro l hl
    rw [ha l]
    exact digit_congr_mod _ _ _ _ _ (hT l (by omega)).symm
  rw [reduction_eq_iff_congruent L, T_zero_sub_eq_pow_mul_T_sub L ω' ω c (j + 1) hDigitsAgree]
  exact dvd_mul_right _ _

theorem delta_determinedBy_prefixMod (j : ℕ) (hj : j < S.r) :
    determinedBy (fun ω => ((fun i : Fin (j + 1) => L.δ i ω), L.V ω, L.A ω))
      (fun ω => (L.upper_companion (j + 1) ω, L.V ω, L.A ω)) := by
  intro ω ω' h
  simp only [Prod.mk.injEq] at h ⊢
  obtain ⟨hres, hV, hA⟩ := h
  refine ⟨?_, hV, hA⟩
  funext i c
  have ha : ∀ l, L.baseVal3 l ω c = L.baseVal3 l ω' c := fun l => by simp only [Construction3.baseVal3, hV, hA]
  have hdvd : (S.P : ℤ) ^ (j + 1) ∣ L.T 0 ω' c - L.T 0 ω c :=
    (reduction_eq_iff_congruent L (j + 1) ω ω' c).1 (congrFun hres c)
  have hP : (S.P : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne S.P
  have key : ∀ m ≤ j + 1, ∀ l < m, L.T l ω c % S.P = L.T l ω' c % S.P := by
    intro m
    induction m with
    | zero => intro _ l hl; omega
    | succ m ih =>
      intro hm l hl
      have ih' := ih (by omega)
      by_cases hlm : l < m
      · exact ih' l hlm
      · have hl' : l = m := by omega
        rw [hl']
        have hDigitsAgree : ∀ l' < m,
            digitValue S.P l' (L.baseVal3 l' ω' c) (L.T l' ω' c) = digitValue S.P l' (L.baseVal3 l' ω c) (L.T l' ω c) := by
          intro l' hLt
          rw [ha l']
          exact digit_congr_mod _ _ _ _ _ (ih' l' hLt).symm
        rw [T_zero_sub_eq_pow_mul_T_sub L ω' ω c m hDigitsAgree] at hdvd
        have h1 : (S.P : ℤ) ^ m * S.P ∣ (S.P : ℤ) ^ m * (L.T m ω' c - L.T m ω c) := by
          rw [← pow_succ]
          exact (pow_dvd_pow _ hm).trans hdvd
        have h2 := (mul_dvd_mul_iff_left (pow_ne_zero m hP)).1 h1
        exact Int.modEq_iff_dvd.2 h2
  exact (delta_eq_iff_T_emod_eq L i ω ω' c (ha i)).2 (key (j + 1) le_rfl i i.isLt)

end ZetaTheory.Local2.ModularCascade.WeightedSupportSystem
