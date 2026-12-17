import UpChebTrialLocal
namespace Erdos137.Calibration.Edge
open NumberField Finset Erdos137.Scalar.Frame Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone WindowPrice Profile
open scoped Classical BigOperators
noncomputable section
set_option quotPrecheck false
variable {K X Y Λ σ : Type} [Field K] [NumberField K] {n b G : ℕ}
    {α β : Type} [IsGalois ℚ K] [Profiles]
    {P : History G σ → Packets K Λ G (n+n) b}
    {C : Menu K α β σ G (n+n)} {k : Λ → ℕ}
    {B H D top cap : ℝ} {m : SweepScale C k B top cap}
    {a : History G σ} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {A : Env X} {Z : Env Y} {p : Fin G} {t : Fin (n+n)}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
local notation "Rows" => OtherWords (m:=fun _ : Fin G => n+n) p t
local notation "ix" => twinIndex p t
local notation "wd" => fun _ : Fin G => n+n
namespace Trial

def lin {ι : Type} [Fintype ι] (d : ι → X → 𝓞 K) :
    (ι → 𝓞 K) →ₗ[𝓞 K] (X → 𝓞 K) where
  toFun r x := ∑ i, r i * d i x
  map_add' _ _ := by funext x; simp [add_mul,sum_add_distrib]
  map_smul' _ _ := by funext x; simp [mul_sum,mul_assoc]

theorem single {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → X → 𝓞 K) (i : ι) (x : X) :
    lin d (Pi.single i 1) x = d i x := by
  simp only [lin,LinearMap.coe_mk,AddHom.coe_mk]
  rw [sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  simp

structure Blocks (p : Fin G) (t : Fin (n+n)) (A : Env X) (Z : Env Y)
    (r : RawPacket C k P m a) where
  left : X ≃ ∀ d : OtherWords (m:=fun _ : Fin G => n+n) p t × Fin n, r.X (twinIndex p t (d.1,.inl d.2))
  right : Y ≃ ∀ d : OtherWords (m:=fun _ : Fin G => n+n) p t × Fin n, r.X (twinIndex p t (d.1,.inr d.2))
  iso : (P a).A.IsIso (A.prod Z) (r.e.trans (splitBox (twinIndex p t) left right).symm)
  S : Λ → Test K A
  T : Λ → Test K Z
  tests : ∀ l, (P a).T l = (pairedTest (S l) (T l)).pull iso.local

namespace Blocks
variable {r : RawPacket C k P m a} (U : Blocks p t A Z r)
def reindex := r.e.trans (splitBox ix U.left U.right).symm

theorem project (u : Fin b) (j : Fin G → Fin (n+n)) (v : X × Y) :
    datum (m:=wd) ((P a).Φ u) j (U.reindex.symm v) =
      r.z u j (splitBox ix U.left U.right v j) := by
  rw [r.value]
  simp [reindex]

def active (u : Fin b) (d : Rows × Fin n) (x : X) :=
  r.z u (ix (d.1,.inl d.2)) (U.left x d)
def blank (u : Fin b) (d : Rows × Fin n) (y : Y) :=
  r.z u (ix (d.1,.inr d.2)) (U.right y d)

theorem active_typed (u : Fin b) (d : Rows × Fin n) :
    A.Typed ((P a).c u).J (U.active u d) := by
  intro x y h
  let z := Classical.arbitrary Y
  have ht := ((P a).typed u (ix (d.1,.inl d.2))).comp U.iso.symm.local
  have hxy := @ht (x,z) (y,z) ⟨h,Env.rel_refl⟩
  change datum (m:=wd) ((P a).Φ u) _ (U.reindex.symm (x,z)) =
    datum (m:=wd) ((P a).Φ u) _ (U.reindex.symm (y,z)) at hxy
  rw [U.project,U.project,splitBox_left _ _ _ _ d,splitBox_left _ _ _ _ d] at hxy
  exact hxy

theorem blank_typed (u : Fin b) (d : Rows × Fin n) :
    Z.Typed ((P a).c u).J (U.blank u d) := by
  intro x y h
  let z := Classical.arbitrary X
  have ht := ((P a).typed u (ix (d.1,.inr d.2))).comp U.iso.symm.local
  have hxy := @ht (z,x) (z,y) ⟨Env.rel_refl,h⟩
  change datum (m:=wd) ((P a).Φ u) _ (U.reindex.symm (z,x)) =
    datum (m:=wd) ((P a).Φ u) _ (U.reindex.symm (z,y)) at hxy
  rw [U.project,U.project,splitBox_right _ _ _ _ d,splitBox_right _ _ _ _ d] at hxy
  exact hxy

def split : Split K Λ A Z b p t where
  c := (P a).c
  f u := lin (U.active u)
  g u := lin (U.blank u)
  left := fun u v _ _ h => sum_congr rfl fun i _ => congrArg (v i * ·) (U.active_typed u i h)
  right := fun u v _ _ h => sum_congr rfl fun i _ => congrArg (v i * ·) (U.blank_typed u i h)
  S := U.S
  T := U.T
  ω := (P a).ω
  base := (P a).base

def grouping : Grouping (P a) U.split.packets where
  e := U.reindex
  iso := U.iso
  prior := U.tests
  cut := rfl
  mass := rfl
  price := rfl
  coords := by
    intro u j x
    rw [r.value]
    change _ = splice ix (lin (U.active u)) (lin (U.blank u)) (Pi.single j 1) (U.reindex x)
    rw [splice_coordinates ix U.left U.right _ _ (r.z u)
      (fun i y => single (U.active u) i y) (fun i y => single (U.blank u) i y)]
    simp [reindex]
end Blocks
end Trial
end
end Erdos137.Calibration.Edge
open Erdos137.Calibration.Edge.Trial
#print axioms Blocks.split
#print axioms Blocks.grouping
