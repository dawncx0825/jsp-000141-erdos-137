import ScalarFrameEndLeaves
import ScalarFrameEndGate

namespace Erdos137.Scalar.Frame.Cold.Prior.Output
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow Alphabet Profile
open scoped Classical BigOperators
noncomputable section
variable {K ι P Q Z : Type} [Field K] [NumberField K]
    {S : ι → Sector} {t e h : ℝ} {n d : ℕ} {p : Q → P → Fin n → ι}
    {H : Q → ℝ} {I : P → Fin n → Sector} {T : Finset P} {J : Sector}
    {weight : P → ℝ}
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}

variable [Fintype ι] (u : Tape K ι S t) [Fintype Z] [Fintype Q]
    (F : Factory K Z Q n e H weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i)
    (M : ScaledModel v κ) [M.WindowLaws]

def Tape.allowance (p : Q → P → Fin n → ι) := F.allowance (Alphabet.before u.f p)

set_option maxHeartbeats 1000000 in
theorem Tape.cap_bound {E : ℝ} (hm : ∀ i, h ≤ u.top i)
    (hc : (u.leaves M h).UB ⊥ (Asymptotic.const M.U (h*E))) :
    let V := F.run (typedBefore S u.f u.typed p hs)
    (extendRead V.work (u.marks.read M ⊔ u.leaves M h)).UB ⊥
      (Asymptotic.const M.U ((current u F hs).base + u.allowance F p +
        h*(E-u.length))) := by
  let hx := typedBefore S u.f u.typed p hs
  let V := F.run hx
  have h₁ := (u.reduced M hm hc).comap (.of_forall fun _ => V.work.loc)
  have h₂ := (F.spec hx).1.high M
  have hb := h₁.sup h₂
  rw [Read.comap_bot (.of_forall fun _ => V.work.loc),sup_bot_eq,← map_add] at hb
  refine hb.weaken (Asymptotic.const_le.mpr ?_)
  change _ + (V.work.base + V.work.err) ≤ V.work.base + capacity S u.key u.bands u.top +
    F.allowance (Alphabet.before u.f p) + _
  have he : V.work.err ≤ F.allowance (Alphabet.before u.f p) := (F.spec hx).2.2.1
  linarith only [he]

set_option maxHeartbeats 1100000 in
theorem Tape.low_bound (hm : ∀ i, 0 ≤ u.top i) :
    ((current u F hs).marker.read M).UB ⊥
      (Asymptotic.const M.U ((current u F hs).base + u.allowance F p)) := by
  have hb := u.cap_bound F hs M hm (u.leaves_bound M le_rfl)
  rw [zero_mul,add_zero] at hb
  let V := F.run (typedBefore S u.f u.typed p hs)
  change ((u.marks.pull V.work.loc + V.work.aux).read M).UB _ _
  rw [Test.read_add,Test.read_pull]
  refine hb.mono (sup_le_sup ?_ le_rfl) le_rfl
  rw [Read.comap_sup (.of_forall fun _ => V.work.loc)]
  exact le_sup_left

set_option maxHeartbeats 1600000 in
theorem Tape.high_bound {E : ℝ} (hh : 0 ≤ h) (hm : ∀ i, h ≤ u.top i)
    (hc : (u.leaves M h).UB ⊥ (Asymptotic.const M.U (h*E)))
    (hu : ∀ q, h ≤ levelTop (H q) d)
    {R : Type} [Fintype R] (r : R → Query K (Q → Vec K n) J)
    (hr : ∀ j, (r j).t ≤ h) :
    let U := current u F hs
    ((U.marker + outputs r U.typed).read M).UB ⊥
      (Asymptotic.const M.U (U.base + u.allowance F p +
        h*(E-u.length))) := by
  let hx := typedBefore S u.f u.typed p hs
  let V := F.run hx
  refine (u.cap_bound F hs M hm hc).mono ?_ le_rfl
  change ((u.marks.pull V.work.loc + V.work.aux + outputs r (vector_typed V)).read M) ≤ _
  rw [Test.read_add,Test.read_add,Test.read_pull]
  refine Read.le_iff.mpr fun W z hz => ?_
  obtain ⟨hrd,ha⟩ := World.sees_sup.mp hz
  obtain ⟨hz₀,hmk⟩ := (World.sees_comap (.of_forall fun _ => V.work.loc)).mp hrd
  obtain ⟨hm',hl⟩ := World.sees_sup.mp hmk
  refine World.sees_sup.mpr ⟨World.sees_sup.mpr
    ⟨(World.sees_comap (.of_forall fun _ => V.work.loc)).mpr ⟨hz₀,hm'⟩,ha⟩,
    (read_outputs r (vector_typed V) hz₀).mpr ?_⟩
  have hv : W.At (up h) (fun i w => vector V (z i w)) := by
    refine World.at_pi.mpr fun q => term_depth hh (hu q)
      ((F.spec hx).2.1 M W z (by rw [Test.scale_one]; exact ha) q (mem_univ q)) ?_
    intro l _
    exact World.at_pi.mpr fun k => u.leaves_at hl (p q l k)
  intro j
  exact World.hasTapMod_of_at
    ((hz₀.typed (.of_forall fun _ => vector_typed V)).map (fun _ => (r j).g) |>.mono (r j).narrow)
    (hz₀.zero.map (fun _ x => (r j).g (vector V x))) (hv.map (fun _ => (r j).g))
    (fun _ _ => by simpa using hr j)

end
end Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Scalar.Frame.Cold.Prior.Output
#print axioms Tape.low_bound
#print axioms Tape.high_bound
