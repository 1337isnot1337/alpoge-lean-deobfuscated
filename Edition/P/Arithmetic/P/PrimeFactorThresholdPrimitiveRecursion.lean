/- Reading edition
Uses closure under addition, multiplication, squares, cubes and successors to establish
primitive recursiveness of two explicit largest prime factor thresholds.
-/

module
public import P.Arithmetic.F.FactorialAndPowerShiftStatements

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

namespace PrimeFactorThresholdsPrimitiveRecursive

private theorem primrec_pointwise_add {α : Type*} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec (fun x => f x + g x) :=
  Primrec.nat_add.comp hf hg

private theorem primrec_mul_comp {α : Type*} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec (fun x => f x * g x) :=
  Primrec.nat_mul.comp hf hg

private theorem primrec_cube {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec (fun x => f x ^ 3) :=
  (primrec_mul_comp (primrec_mul_comp hf hf) hf).of_eq fun x => by ring

private theorem primrec_square2 {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec (fun x => f x ^ 2) :=
  (primrec_mul_comp hf hf).of_eq fun x => by ring

private theorem primrec_succ {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec (fun x => f x + 1) :=
  primrec_pointwise_add hf (Primrec.const 1)

end PrimeFactorThresholdsPrimitiveRecursive

open PrimeFactorThresholdsPrimitiveRecursive in
theorem prime_factor_thresholds_primrec : PrimeFactorThresholdsPrimitiveRecursive := by
  refine ⟨?_, ?_⟩
  · have hAbsBound : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
    have hLogLe : Primrec (fun p : ℕ × ℕ => p.2) := Primrec.snd
    exact primrec_pointwise_add (primrec_succ hLogLe)
      (primrec_mul_comp (Primrec.const 2400)
        (primrec_square2 (primrec_mul_comp (primrec_succ hAbsBound) (primrec_cube hLogLe))))
  · have hAbsBound : Primrec (fun p : ℕ × ℕ × ℕ => p.1) := Primrec.fst
    have hbase : Primrec (fun p : ℕ × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
    have hshift : Primrec (fun p : ℕ × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
    exact primrec_pointwise_add hshift
      (primrec_mul_comp (Primrec.const 2)
        (primrec_mul_comp (primrec_mul_comp (primrec_succ hAbsBound) (primrec_cube hshift))
          (primrec_square2 hbase)))

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
