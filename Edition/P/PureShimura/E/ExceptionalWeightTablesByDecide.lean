/- Reading edition
Encodes the positive roots of E7 and E6 as integer lists, verifies by kernel decision that
they form weight systems with stated invariants, and factors the type D Cartan matrix.
-/

import Mathlib

set_option autoImplicit false
namespace PureShimura2.LT.R
open Matrix Finset

def hKRate : List (List ℤ) :=
  [[1,0,0,0,0,0,0],[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],
   [1,0,1,0,0,0,0],[0,1,0,1,0,0,0],[0,0,1,1,0,0,0],[0,0,0,1,1,0,0],[0,0,0,0,1,1,0],[0,0,0,0,0,1,1],[1,0,1,1,0,0,0],
   [0,1,1,1,0,0,0],[0,1,0,1,1,0,0],[0,0,1,1,1,0,0],[0,0,0,1,1,1,0],[0,0,0,0,1,1,1],[1,1,1,1,0,0,0],[1,0,1,1,1,0,0],
   [0,1,1,1,1,0,0],[0,1,0,1,1,1,0],[0,0,1,1,1,1,0],[0,0,0,1,1,1,1],[1,1,1,1,1,0,0],[1,0,1,1,1,1,0],[0,1,1,2,1,0,0],
   [0,1,1,1,1,1,0],[0,1,0,1,1,1,1],[0,0,1,1,1,1,1],[1,1,1,2,1,0,0],[1,1,1,1,1,1,0],[1,0,1,1,1,1,1],[0,1,1,2,1,1,0],
   [0,1,1,1,1,1,1],[1,1,2,2,1,0,0],[1,1,1,2,1,1,0],[1,1,1,1,1,1,1],[0,1,1,2,2,1,0],[0,1,1,2,1,1,1],[1,1,2,2,1,1,0],
   [1,1,1,2,2,1,0],[1,1,1,2,1,1,1],[0,1,1,2,2,1,1],[1,1,2,2,2,1,0],[1,1,2,2,1,1,1],[1,1,1,2,2,1,1],[0,1,1,2,2,2,1],
   [1,1,2,3,2,1,0],[1,1,2,2,2,1,1],[1,1,1,2,2,2,1],[1,2,2,3,2,1,0],[1,1,2,3,2,1,1],[1,1,2,2,2,2,1],[1,2,2,3,2,1,1],
   [1,1,2,3,2,2,1],[1,2,2,3,2,2,1],[1,1,2,3,3,2,1],[1,2,2,3,3,2,1],[1,2,2,4,3,2,1],[1,2,3,4,3,2,1],[2,2,3,4,3,2,1]]
def pm (L : List (List ℤ)) : List (List ℤ) := L ++ L.map (·.map Neg.neg)
def listToVec (n : ℕ) (l : List ℤ) : Fin n → ℤ := fun i => l.getD i 0
def listDot : List ℤ → List ℤ → ℤ
  | a :: l, b :: m => a * b + listDot l m
  | _, _ => 0
def ResidueVector : ℕ → List (List ℤ)
  | 0 => [[]]
  | n + 1 => (ResidueVector n).flatMap fun l => [-1 :: l, 0 :: l, 1 :: l]
theorem ofList_ofFn {n : ℕ} (x : Fin n → ℤ) : listToVec n (List.ofFn x) = x := funext fun i => by simp [listToVec]
theorem listDot_eq_dotProduct {n : ℕ} (l : List ℤ) (x : Fin n → ℤ) : listDot l (List.ofFn x) = listToVec n l ⬝ᵥ x := by
  induction n generalizing l with
  | zero => cases l <;> rfl
  | succ n i => cases l <;> simp [listDot, listToVec, dotProduct, Fin.sum_univ_succ, i]
theorem ofFn_mem_signVectors {n : ℕ} (x : Fin n → ℤ) (h : ∀ i, -1 ≤ x i ∧ x i ≤ 1) : List.ofFn x ∈ ResidueVector n := by
  induction n with
  | zero => simp [ResidueVector]
  | succ n i =>
    refine List.mem_flatMap.2 ⟨_, i (fun j => x j.succ) fun j => h _, ?_⟩
    have := h 0
    simp only [List.ofFn_succ, List.mem_cons, List.cons.injEq, and_true]
    omega
structure HasRootRealization {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (L : List (List ℤ)) (g : ℤ) (d : ℕ) : Prop where
  nd : L.Nodup ∧ ∀ l ∈ L, List.ofFn (listToVec n l) = l ∧ listToVec n l ⬝ᵥ M *ᵥ listToVec n l = 2
  one : ∀ i, List.ofFn (Pi.single i 1 : Fin n → ℤ) ∈ L
  hReduceClosed : ∀ l ∈ L, ∀ i, List.ofFn (listToVec n l - Pi.single i ((listToVec n l ᵥ* M) i)) ∈ L
  killingMatrix2 : ∀ i j, (L.map fun l => (listToVec n l ᵥ* M) i * listToVec n l j).sum = if i = j then g else 0
  min : ∀ x ∈ ResidueVector n, (∀ l ∈ L, -1 ≤ listDot l x ∧ listDot l x ≤ 1) → x = List.replicate n 0 ∨ L.countP (listDot · x = 1) = d
def TangentSymplecticCorrespondence := pm hKRate
def SiegelCoordinateChart := pm ((hKRate.filter (·.getD 6 0 = 0)).map (·.take 6))
theorem e7_weight_system : HasRootRealization CartanMatrix.E₇ TangentSymplecticCorrespondence 36 27 ∧ TangentSymplecticCorrespondence.length = 126 :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
theorem e6_weight_system : HasRootRealization CartanMatrix.E₆ SiegelCoordinateChart 24 16 ∧ SiegelCoordinateChart.length = 72 :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

def normProduct (n : ℕ) : Matrix (Fin (n + 3)) (Fin (n + 3)) ℤ := of fun a => Pi.single ⟨min a (n + 1), by omega⟩ 1 +
  Pi.single ⟨min (a + 1) (n + 2), by omega⟩ (if a.1 = n + 2 then 1 else -1)
theorem cartanD_factorization (n : ℕ) : CartanMatrix.D (n + 3) = normProduct n * (normProduct n)ᵀ ∧
    ∀ i j, (∃ v, v ᵥ* normProduct n = Pi.single i 1 + Pi.single j 1) ∧ ∃ v, v ᵥ* normProduct n = Pi.single i 1 - Pi.single j 1 := by
  let M := normProduct n
  let Λ := LinearMap.range M.vecMulLinear
  have r : ∀ a, M a ∈ Λ := fun a => ⟨Pi.single a 1, single_one_vecMul a M⟩
  have s : ∀ i, Pi.single 0 1 - Pi.single i 1 ∈ Λ := fun i => by
    induction i using Fin.induction with
    | zero => simp
    | succ i h =>
      convert add_mem h (r i.castSucc) using 1
      ext j
      have := i.2
      simp only [M, normProduct, of_apply, Pi.add_apply, Pi.sub_apply, Pi.single_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> omega
  refine ⟨Matrix.ext fun a b => ?_, fun i j => ⟨(?_ : _ ∈ Λ), (?_ : _ ∈ Λ)⟩⟩
  · change _ = (_ + _) ⬝ᵥ M b
    simp only [M, normProduct, CartanMatrix.D, add_dotProduct, single_dotProduct, of_apply, Pi.add_apply, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> omega
  · convert sub_mem (add_mem (r (Fin.last _)) (add_mem (s ⟨n + 1, by omega⟩) (s (Fin.last _)))) (add_mem (s i) (s j)) using 1
    rw [show M (Fin.last _) = Pi.single ⟨n + 1, by omega⟩ 1 + Pi.single (Fin.last _) 1 from funext fun j => by simp [M, normProduct, Fin.last]]
    abel
  convert sub_mem (s j) (s i) using 1
  abel

end PureShimura2.LT.R
