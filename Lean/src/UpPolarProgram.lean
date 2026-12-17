import UpPolarRowTest
namespace Erdos137.Calibration
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Cone ProbeCalculus NumberField Finset Filter Jets Profile
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Clear
open scoped Classical BigOperators
noncomputable section
variable {K X Y : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] {A : Env X}
    [Finite Y] [Nonempty Y] {B : Env Y} {n : ℕ} {I : Type} [Fintype I]
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

structure RowProgram (K : Type) [Field K] [NumberField K]
    (A : Env X) (B : Env Y) (n : ℕ) (I : Type) where
  c : I → Cut
  d : I → ℝ
  r : ℕ → ℝ
  M : Matrix (Fin n) (Fin n) (𝓞 K)
  Q : Matrix (Fin n) (Fin n) (𝓞 K)
  Φ : I → (Fin n → 𝓞 K) →ₗ[𝓞 K] (X → 𝓞 K)
  Ψ : I → (Fin n → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K)
  active : ∀ i a, A.Typed (c i).J (Φ i a)
  spare : ∀ i a, B.Typed (c i).J (Ψ i a)

namespace RowProgram
variable (P : RowProgram K A B n I) (S : Test K A) (T : Test K B)

def xTest (h : Fin n → ℝ) := S + rowTest P.c (fun i j => P.Φ i (P.M j))
  (fun i _ => (P.active i _).mono (P.c i).le) (fun i j => P.d i + h j)

def yTest (h : ℝ) := T + rowTest P.c (fun i j => P.Ψ i (basis j))
  (fun i _ => (P.spare i _).mono (P.c i).le) (fun i _ => P.d i + h)

def forward := pairedTest (P.xTest S (fun j => P.r (j.val+1))) (P.yTest T (P.r 0))

def center := S + rowTest P.c (fun i j => P.Φ i (basis j))
  (fun i _ => (P.active i _).mono (P.c i).le) (fun i _ => mid (P.d i) P.r)

def reverse :=
  pairedTest S T +
    rowTest P.c (fun i => coupleRows (firstOf (P.Φ i) Y) (lastOf (P.Ψ i) X) (P.Q*P.M))
      (fun i => pair_typed _ _ _ (first_typed (P.active i) B) (last_typed (P.spare i) A))
      (fun i => back (P.d i) P.r) +
    (rowTest P.c (fun i j => P.Ψ i (basis j))
      (fun i _ => (P.spare i _).mono (P.c i).le) (fun i _ => P.d i)).pull (Env.local_snd (A:=A))

omit [Finite Y] [Nonempty Y] in
theorem center_read :
    (P.center S).read L = S.read L ⊔ tapsAt L.series A P.c P.Φ (fun i => mid (P.d i) P.r) := by
  rw [center,Test.read_add,read_rows]; rfl

theorem reverse_read :
    (pairedTest S T).read L ⊔ univ.sup (fun i => rearRows (P.Q*P.M)
      (firstOf (P.Φ i) Y) (lastOf (P.Ψ i) X) L.series (A.prod B) (P.c i) (P.d i) P.r) ≤
      (P.reverse S T).read L := by
  rw [reverse,Test.read_add,Test.read_add,read_rows,read_rows_right]
  refine sup_le (le_sup_left.trans le_sup_left) (Finset.sup_le fun i hi => sup_le ?_ ?_)
  · apply le_sup_of_le_left; apply le_sup_of_le_right; exact le_sup (f:=fun i => levels L.series (A.prod B) (P.c i) (coupleRows (firstOf (P.Φ i) Y) (lastOf (P.Ψ i) X) (P.Q*P.M)) (back (P.d i) P.r)) hi
  apply le_sup_of_le_right; exact le_sup (f:=fun i => levels L.series (A.prod B) (P.c i) (fun j x => P.Ψ i (basis j) x.2) (fun _ => P.d i)) hi

theorem forward_read :
    (pairedTest S T).read L ⊔ univ.sup (fun i => frontRows P.M
      (firstOf (P.Φ i) Y) (lastOf (P.Ψ i) X) L.series (A.prod B) (P.c i) (P.d i) P.r) ≤
      (P.forward S T).read L := by
  unfold forward pairedTest xTest yTest
  rw [map_add,map_add,Test.read_add,Test.read_add,Test.read_add,Test.read_add,
    read_rows_left,read_rows_right]
  refine sup_le (sup_le_sup le_sup_left le_sup_left) (Finset.sup_le fun i hi => sup_le ?_ ?_)
  · apply le_sup_of_le_left; apply le_sup_of_le_right; exact le_sup (f:=fun i => levels L.series (A.prod B) (P.c i) (fun j x => P.Φ i (P.M j) x.1) (fun j => P.d i + P.r (j.val+1))) hi
  apply le_sup_of_le_right; apply le_sup_of_le_right; exact le_sup (f:=fun i => levels L.series (A.prod B) (P.c i) (fun j x => P.Ψ i (basis j) x.2) (fun _ => P.d i + P.r 0)) hi

end RowProgram
end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.RowProgram.reverse_read
#print axioms Erdos137.Calibration.RowProgram.forward_read
