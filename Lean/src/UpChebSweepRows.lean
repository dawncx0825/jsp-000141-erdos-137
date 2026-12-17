import UpChebSweepWord

namespace Erdos137.Calibration.Edge.Half
open NumberField Finset Erdos137.Scalar.Frame Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone WindowPrice Profile
open scoped Classical BigOperators
noncomputable section
set_option quotPrecheck false
variable {K X Y Λ σ : Type} [Field K] [NumberField K] {n b G : ℕ}
    (p : Fin G) (t : Fin (n+n))
local notation "Rows" => OtherWords (m:=fun _ : Fin G => n+n) p t

def repack (f : (Rows × Fin n → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K)) :
    (Word (width p n) → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K) where
  toFun z := f (z ∘ lanes p t)
  map_add' a b := map_add f (a ∘ lanes p t) (b ∘ lanes p t)
  map_smul' c a := map_smul f c (a ∘ lanes p t)

theorem repack_datum (f : (Rows × Fin n → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K)) (a : Rows × Fin n) :
    datum (m:=width p n) (repack p t f) (lanes p t a) = f (Pi.single a 1) := by
  change f _ = _
  apply congrArg f
  funext b
  simp [Function.comp, Pi.single_apply]

variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {A : Env X} {B : Env Y}
    (x : State K σ G (n+n)) (F : Split K Λ A B b p t) (D : ℝ)
local notation "wd" => (fun _ : Fin G => n+n)
local notation "m₀" => width p n
local notation "R₀" => F.program x D 0 0 0
local notation "Φ₀" => fun u => repack p t (F.g u)

theorem blank_basis (u : Fin b) (g : Rows) (i : Fin n) :
    (R₀).Ψ (u,g) (basis i) = wordForm (factors p x) (repack p t (F.g u)) (lanes p t (g,i)) := by
  change F.g u (halfCoeffs p t x.mat g (basis i)) = F.g u _
  refine congrArg (F.g u) (funext ?_)
  rintro ⟨a,j⟩
  exact (factor_eq p t x g a i j).symm

theorem blank_typed (u : Fin b) (j : Word (width p n)) :
    B.Typed (F.c u).J (datum (m:=m₀) (repack p t (F.g u)) j) :=
  F.right _ _

def level (z : ℝ) (w : Word (width p n)) :=
  laneBase (m:=wd) p t D x.step (restore p t w) + z

theorem level_lanes (z : ℝ) (g : Rows) (i : Fin n) :
    level p t x D z (lanes p t (g,i)) = laneBase (m:=wd) p t D x.step g + z := by
  rw [level,restore_lanes]

variable [IsGalois ℚ K] [Profiles]

theorem blank_test (z : ℝ) (l : Λ) :
    pack (factors p x) F.c Φ₀ (blank_typed p t F) (F.T l) (level p t x D z) =
      (R₀).yTest (F.T l) z := by
  unfold pack batch RowProgram.yTest rowTest
  rw [Fintype.sum_prod_type]
  refine congrArg (F.T l + ·) (sum_congr rfl fun u _ => ?_)
  rw [← (lanes p t).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun g _ => sum_congr rfl fun i _ => ?_
  exact congrArg₂ Test.tap (Tap.ext rfl (blank_basis p t x F D u g i).symm rfl)
    (level_lanes p t x D z g i)

theorem blank_cost (W : WindowPrice.System K) (z : ℝ) (l : Λ) :
    W.C.cost (pack (factors p x) F.c Φ₀ (blank_typed p t F) (F.T l) (level p t x D z)) /
      (b * F.ω * Fintype.card Rows) = F.rightPay W x D z l := by
  rw [blank_test]; rfl

end
end Erdos137.Calibration.Edge.Half
#print axioms Erdos137.Calibration.Edge.Half.blank_basis
#print axioms Erdos137.Calibration.Edge.Half.blank_cost
