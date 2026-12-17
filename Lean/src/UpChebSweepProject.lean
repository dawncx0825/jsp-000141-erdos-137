import UpChebSweepWide
import UpChebSweepAlign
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

open ProbeCalculus.BProbe Erdos137.Scalar.Frame.Clear
variable {α β : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [IsGalois ℚ K] [Profiles] [Fintype σ] [Nonempty σ] [NeZero n]
    {A : Env X} {B : Env Y} (x : State K σ G (n+n)) (D H : ℝ)
    (F : σ → Split K Λ A B b p t) (s : σ) (C : Menu K α β σ G (n+n))
    (v : FinPlace K) (ρ : σ × Fin n → FinPlace K)
    (U : Finset β) (l : β → σ) (q : β → α → Fin n → ℕ)
    (k : ℕ) (j : Λ)

local notation "m₀" => width p n
local notation "lane" => laneBase (m:=fun _ : Fin G => n+n) p t D x.step
local notation "R₀" => ledger p (fun i : Fin n => Fin.natAdd n i) C x.history
local notation "S₀" => scales p (fun i : Fin n => Fin.natAdd n i) C x.history
local notation "W₀" => factors p x
local notation "f₀" => F s
local notation "Φ₀" => fun u => repack p t ((F s).g u)
local notation "ℓ₀" => fun i => ((F i).program x D 0 0 0).Φ
local notation "G₀" => ((F s).program x D 0 0 0).Ψ
local notation "h₀" => evenDepth n H
local notation "step" => ((Fintype.card σ:ℝ)⁻¹ * (H/2))
local notation "endpoints" => level p t x D (H/2+step)
attribute [local instance] nonempty

set_option linter.unusedSectionVars false
local notation "wd" => (fun _ : Fin G => n+n)
local notation "θ₀" => fun i : Fin n => Fin.natAdd n i.rev
local notation "a₀" => (x.basal p s).history

def embed (w : Word (width p n)) (q : Fin G) := liftAt p θ₀ q (w q)
theorem embed_lane (g : Rows) (i : Fin n) :
    embed p (lanes p t (g,i)) = twinIndex p t (g,Sum.inr i) := by
  funext q
  change liftAt p θ₀ q (insert p t g i q) =
    plainWords (m:=wd) p t (g,Fin.natAdd n i) q
  by_cases h : q = p
  · subst q
    rw [plain_at,insert_here]; simp [liftAt]
  rw [plain_off (m:=wd) p t _ _ _ h,lift_off p _ _ h,insert_off p t _ _ _ h]; rfl

theorem blank_datum (u : Fin b) (w : Word (width p n)) (z : X) (y : Y) :
    datum (m:=wd) ((F s).packets.Φ u) (embed p w) (z,y) =
      datum (m:=m₀) (repack p t ((F s).g u)) w y := by
  obtain ⟨⟨g,i⟩,rfl⟩ := (lanes p t).surjective w
  rw [embed_lane,repack_datum]
  unfold datum
  change splice (twinIndex p t) ((F s).f u) ((F s).g u) _ (z,y) = _
  exact congrFun (splice_right (twinIndex p t) ((F s).f u) ((F s).g u) (g,i)) (z,y)

theorem see_pair {κ : ℝ} (L : ScaledModel v κ) (V : World L.series)
    (z : X) (y : V.Val (fun _ => Y)) (hy : V.Sees (((F s).T j).read L) y) :
    V.Sees (((F s).packets.T j).read L) (fun i w => (z,y i w)) := by
  change V.Sees ((pairedTest _ _).read L) _
  rw [read_paired]
  have hz := V.sees_const (((F s).S j).read L) (fun _ => z)
  have hu : V.Assigns (fun _ => A.prod B) (fun i w => (z,y i w)) :=
    World.assigns_prod.mpr ⟨hz.assigns,hy.assigns⟩
  exact World.sees_sup.mpr ⟨World.sees_left.mpr ⟨hu,hz⟩,World.sees_right.mpr ⟨hu,hy⟩⟩

theorem order_old {a : β} (h : C.R.pos a ≠ p) (r : α) (w : Word (width p n)) :
    (R₀).q a r (w (C.R.pos a)) =
      (C.ledger a₀).q a r (embed p w (C.R.pos a)) := by
  simp [ledger,Menu.ledger,State.basal,Function.update_of_ne h,embed,lift_off p _ _ h]

end
end Erdos137.Calibration.Edge.Half
#print axioms Erdos137.Calibration.Edge.Half.blank_datum
#print axioms Erdos137.Calibration.Edge.Half.see_pair
