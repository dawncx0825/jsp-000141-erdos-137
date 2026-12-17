import ScalarFrameShadowSignals
import UpTapBranchLow

namespace Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Jets
open Erdos137.Up Calendar
open scoped Classical BigOperators
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable {K I : Type} [Field K] [NumberField K] [Fintype I] {N Z G : ℕ}
  (B : Signals I K N Z G)

attribute [local instance] Erdos137.Relative.Reading.finite Erdos137.Relative.Reading.nonempty
open Erdos137.Price Erdos137.Relative.Joint

variable {e : ℝ} {H : B.J × I → ℝ} {f : Parts N Z → Sector}
    {J : Sector} (F : Group B e H f J) (V : Stage K F.work.env) (hV : V.Flat)

def loaded := lift B (F.work.join V) (F.flat.comp hV)

local notation "C" => loaded B F V hV

variable [IsGalois ℚ K] [IsTotallyComplex K]
  {M : ℕ} [NeZero M] {ζ : K} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  (Y U : I → Actual K) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t N Z (Y i) (fee i)) (A : Arrangement hζ Y U fee D)
  (cmd : Signals.Commands (loaded B F V hV))
  {v : FinPlace K} {α : ℝ} {L : ScaledModel v B.κ} {W : World L.series}


def vector (q : B.J × I) (z : V.Y) := F.out q (V.proj z)

def mix (i : I) (p : B.J × Fin (Calendar.batch G) → 𝓞 K) (z : V.Y) :=
  ∑ j, p j * vector B F V (j.1,i) z j.2

omit [IsGalois ℚ K] [IsTotallyComplex K] in
theorem mix_typed (i : I) (p : B.J × Fin (Calendar.batch G) → 𝓞 K) :
    V.env.Typed J (mix B F V i p) := by
  intro z z' h
  unfold mix vector
  exact sum_congr rfl fun j _ => by rw [F.typed _ (V.loc h)]

def auxiliary : Test K (C).env := (F.work.join V).aux

omit [IsGalois ℚ K] [IsTotallyComplex K] in
theorem aux_taps : (auxiliary B F V hV).Taps := (F.work.join V).taps

theorem branch (hf : fixed B f)
    (haux : ∃ R : Test K (C).env, cmd.rest = auxiliary B F V hV + R)
    (x : W.Val (fun _ => V.Y))
    (hx : W.Sees ((((C).read hζ Y U fee D A cmd).neutral.scale α).read L) x)
    (j : B.J) (i : I) (r : Fin (Calendar.batch G)) :
    PacketBranch (C) (W:=W) x j i e (α*H (j,i)) J
      (fun l w => vector B F V (j,i) (x l w) r) := by
  have he : ∃ R : Test K (C).env, ((C).read hζ Y U fee D A cmd).neutral = auxiliary B F V hV + R := by
    obtain ⟨R,hr⟩ := haux
    simp only [Signals.read,Signals.scheduledPlan,nowPlan,pool,show_catalog,hr,add_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨R,hr⟩ := he
  erw [hr,map_add,Test.read_add,World.sees_sup] at hx
  have hz := (F.work.join_seen V x hx.1).1
  have hi : (fun l => ((C).C (j,i,l)).I) =
      (fun l : Parts N Z => fun _ : Fin (Calendar.batch G) => f l) := by
    funext l s
    exact hf j i l s
  unfold PacketBranch
  rw [hi]
  exact F.ok L W _ hz (j,i) (mem_univ _) r

end
end Erdos137.Scalar.Frame.Cold.Shadow
