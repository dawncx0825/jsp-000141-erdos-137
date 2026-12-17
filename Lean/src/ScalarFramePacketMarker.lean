import ScalarFrameBranch

namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice ProbeCalculus Cone Filter NumberField Finset Erdos137.Up Erdos137.Relative.Joint
open Erdos137.Price
open scoped Classical BigOperators
noncomputable section
attribute [local instance] Erdos137.Relative.Reading.finite Erdos137.Relative.Reading.nonempty
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  {M N Z G : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  {I : Type} [Fintype I] (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t N Z (V i) (fee i)) (A : Arrangement hζ V U fee D)
  (B : Signals I E N Z G) (cmd : B.Commands)
  {v : FinPlace E} {a : ℝ} {L : ScaledModel v B.κ} {W : World L.series}

def PacketBranch (x : W.Val (fun _ => B.S)) (j : B.J) (i : I)
    (e h : ℝ) (J : Sector) (y : Observation W) : Prop :=
  Branch W e (fun l : Parts N Z => portion l)
    (fun l => (B.C (j,i,l)).I) (fun l r k w => (B.C (j,i,l)).signal r (x k w))
    h 0 univ J y

theorem packet_marker [L.WindowLaws] (x : W.Val (fun _ => B.S))
    (hx : W.Sees (((B.read hζ V U fee D A cmd).neutral.scale a).read L) x)
    (j : B.J) (i : I) (g : Gal(E/ℚ)) (u : ↥A.m.s)
    {e h : ℝ} {J : Sector} {y : Observation W}
    (he : e < 1) (hh : ∀ l : Parts N Z, ∀ d : ℕ, portion l = 1/(2:ℝ)^d →
      (Calendar.pad G).z ≤ (1-e)^d ∧ levelTop h d ≤ a*B.H)
    (hb : PacketBranch B (W:=W) x j i e h J y) :
    Emits L W g⁻¹ J ((A.m.band u).scale B.κ B.hk) (A.orders i g u) h y := by
  let Q (l : Parts N Z) := u ∈ A.m.active ((D i).V l) g
  have heq : A.orders i g u = countAt Q univ := by
    unfold Arrangement.orders countAt
    apply congrArg Finset.card
    ext l
    simp [Q]
  rw [heq]
  have h0 : levelTop h 0 = h := by simp [levelTop]
  refine Eq.mp (congrArg (fun t => Emits L W g⁻¹ J ((A.m.band u).scale B.κ B.hk) (countAt Q univ) t y) h0) ?_
  exact Branch.emission g Q (Calendar.pad G) (A.m.band u) B.hk he
    portion_pos
    (fun l hl r => active_read hζ V U fee D A B cmd L W x hx j i l r g u hl)
    (fun l r => hx.assigns.typed (.of_forall fun _ => (B.C (j,i,l)).typed r))
    (fun l r => hx.assigns.zero.map (fun _ => (B.C (j,i,l)).signal r))
    hh hb (tight_root e _)

end
end Erdos137.Scalar.Frame.Cold
