import UpJetRateEmission
import UpTensorJoinCharges
namespace Erdos137.Scalar.Frame.Cold.Prior.Output
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow Alphabet
open Erdos137.Up
open scoped Classical BigOperators
noncomputable section
variable {K ι : Type} [Field K] [NumberField K]
    {S : ι → Sector} {t : ℝ} (u : Tape K ι S t)
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}

def Tape.marks := ∑ i, mark ((u.typed (u.key i)).post (fun y => u.act i • y)) (u.bands i) (u.top i)

def Tape.includes (j : ι) (g : Gal(K/ℚ)) (B : Band) (p : Padding) :=
  ∀ D, D = p.left B ∨ D = B ∨ D = p.right B →
    ∃ i, u.key i = j ∧ u.act i = g ∧ u.bands i = D ∧ u.top i = t

theorem Tape.read_mark {z : W.Val (fun _ => u.X)} (hz : W.Sees (u.marks.read L) z)
    (j : ι) (g : Gal(K/ℚ)) (B : Band) (p : Padding) (hi : u.includes j g B p) :
    PaddedRead L W (S j) p B g t (fun i w => u.f j (z i w)) := by
  intro D hD
  obtain ⟨i,rfl,rfl,rfl,ht⟩ := hi D hD
  rw [marks,Test.read_sum,World.sees_finset_sup] at hz
  have h := mark_seen _ (hz.2 i (mem_univ i))
  rw [ht] at h
  exact h

variable {P Q Z : Type} [Fintype Q] [Fintype Z] {e : ℝ} {n d : ℕ}
    {p : Q → P → Fin n → ι} {H : Q → ℝ} {I : P → Fin n → Sector}
    {T : Finset P} {J : Sector} {weight : P → ℝ}
    (F : Factory K Z Q n e H weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i)

set_option maxHeartbeats 1600000 in
theorem Tape.emission [L.WindowLaws] {z : W.Val (fun _ => (current u F hs).Ω)}
    (hz : W.Sees ((current u F hs).marker.read L) z)
    (q : Q) (i : Fin n) (g : Gal(K/ℚ)) (R : P → Prop) (pad : Padding)
    (B : Band) {κ₀ : ℝ} (hk : 0 < κ₀) (he : e < 1) (hw : ∀ l, 0 < weight l)
    (ha : ∀ l, R l → ∀ r, u.includes (p q l r) g
      (B.scale (weight l * κ₀) (mul_pos (hw l) hk)) pad)
    {h : ℝ} (hH : h ≤ H q)
    (hh : ∀ l d, weight l = 1/(2:ℝ)^d → pad.z ≤ (1-e)^d ∧ levelTop h d ≤ t)
    {D : Band} (hc : tight e d (B.scale κ₀ hk) D) :
    Emits L W g⁻¹ J D (countAt R T) (levelTop h d)
      (fun a w => (current u F hs).value (z a w) q i) := by
  let ht := typedBefore S u.f u.typed p hs
  let V := F.run ht
  let z₀ : W.Val (fun _ => V.work.Y) := z
  have hread : W.Sees ((u.marks.pull V.work.loc + V.work.aux).read L) z₀ := hz
  rw [Test.read_add,World.sees_sup,Test.read_pull,World.sees_comap (.of_forall fun _ => V.work.loc)] at hread
  have haux : W.Sees ((V.work.aux.scale 1).read L) z₀ := by rw [Test.scale_one];exact hread.2
  have hb := V.ok L W z₀ haux q (mem_univ q) i
  rw [one_mul] at hb
  refine Branch.emission_any g R pad B hk he hw ?_ ?_ ?_ hh (Erdos137.Taps.branch_lower hb hH) hc
  · intro l hl r
    rw [← hs]
    exact u.read_mark hread.1.2 _ _ _ _ (ha l hl r)
  · intro l r
    exact hread.1.2.assigns.typed (.of_forall fun _ => ht q l r)
  intro l r
  exact hread.1.2.assigns.zero.map (fun _ x => Alphabet.before u.f p q l x r)
end
end Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Scalar.Frame.Cold.Prior.Output
#print axioms Tape.read_mark
#print axioms Tape.emission
