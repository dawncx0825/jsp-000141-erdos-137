import ScalarFrameCarryDigits
import ScalarFrameCarryField
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]


def leaf (n : ℕ) : Terms (Option (Fin n)) where
  degree := fun i => i.elim n Fin.val
  tail := Option.isNone

theorem leaf_short (n : ℕ) : (leaf n).Short n := by
  rintro (_|i) h
  · cases h
  exact i.isLt

namespace Uniform
variable (s : Uniform R F) {n N : ℕ}

def atoms (N : ℕ) (d : Fin n → F) (y : R) : Option (Fin n) → s.Trunc N
  | none => s.cut N y
  | some i => s.cut N (s.lift (d i))

theorem atoms_total (N : ℕ) (d : Fin n → F) (y : R) :
    (leaf n).total (s.cut N s.T) (s.atoms N d y) =
      s.cut N (s.expand d + s.T^n*y) := by
  rw [Terms.total,Fintype.sum_option,add_comm,expand,map_add,map_sum,map_mul,map_pow]
  simp [leaf,atoms]

theorem atoms_field (hN : 0 < N) (d : Fin n → F) (y : R) :
    (leaf n).fieldEval (s.base hN) n (s.atoms N d y) = d := by
  funext i
  have he : (leaf n).kept i.val = {some i} := by
    ext o
    cases o with
    | none => simp [Terms.kept,leaf]
    | some k => simp [Terms.kept,leaf,Fin.ext_iff]
  change (leaf n).coeff i.val _ = _
  rw [Terms.coeff,he,sum_singleton]
  exact s.lift_reduce _

variable [IsDomain R]

def parse (x : R) (n : ℕ) : Fin n → F := (s.digits n).symm (s.cut n x)

theorem parsed (x : R) (n : ℕ) :
    ∃ y : R, x = s.expand (s.parse x n) + s.T^n*y := by
  have h : s.cut n (s.expand (s.parse x n)) = s.cut n x :=
    (s.digits n).apply_symm_apply _
  obtain ⟨y,hy⟩ := (s.eq _ _ _).mp h.symm
  exact ⟨y,by linear_combination hy⟩

def rest (x : R) (n : ℕ) : R := (s.parsed x n).choose
def series (N n : ℕ) (x : R) := s.atoms N (s.parse x n) (s.rest x n)

theorem series_total (N n : ℕ) (x : R) :
    (leaf n).total (s.cut N s.T) (s.series N n x) = s.cut N x := by
  rw [series,s.atoms_total]
  exact congrArg (s.cut N) (s.parsed x n).choose_spec.symm

theorem series_field (hN : 0 < N) (n : ℕ) (x : R) :
    (leaf n).fieldEval (s.base hN) n (s.series N n x) = s.parse x n :=
  s.atoms_field hN _ _
end Uniform

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
