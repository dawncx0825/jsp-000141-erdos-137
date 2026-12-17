import PricePriorSmall
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
open SectorTap
variable {E X Y : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
  [Finite Y] [Nonempty Y] (A : Env X) (B : Env Y)

def freeProd (E : Type) [Field E] [NumberField E] : Stage E A where
  Y := X × Y
  env := A.prod B
  proj := Prod.fst
  loc := Env.local_fst
  aux := 0
  taps := Test.all_zero _
  base := 0
  err := 0
  extn := by
    intro v κ L a ha
    rw [map_zero,Test.read_zero,mul_zero]
    let T : Read L.series (fun _ => B) := ⊥
    let D : Read L.series (fun _ => A) := ⊥
    have ht : T.right (fun _ => A) ≤ ⊥ ⊔ D.left (fun _ => B) := by
      rw [Read.right,show T = ⊥ from rfl,Read.comap_bot (.of_forall fun _ => Env.local_snd)]
      exact bot_le
    have he := Read.ub_refl (⊥ : Read L.series (fun _ => A.prod B))
    refine ⟨Env.local_fst,fun h => ?_,fun h => ?_⟩
    · simpa [T] using Read.ub_fresh he ht h
    · simpa [T] using Read.bound_fresh he.bound ht h
  balance := by
    intro v κ L a ha V
    change V.cost + _ ≤ (V.left (fun _ => B) ⊔ _).cost ∧
      (V.left (fun _ => B) ⊔ _).cost ≤ V.cost + _
    simp [Read.cost_left]

theorem freeProd_flat : (freeProd A B E).Flat :=
  ⟨Y,inferInstance,inferInstance,Equiv.refl _,fun _ => rfl⟩

end
end Erdos137.Price
#print axioms Erdos137.Price.freeProd
#print axioms Erdos137.Price.freeProd_flat
