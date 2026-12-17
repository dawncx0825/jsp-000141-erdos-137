import OAI.NumberTheory.Beal.JetBounds.BoundedProbes

namespace Erdos137.Price
open OAI.NumberTheory.Beal
open ProbeCalculus Cone Filter ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
  {X Y Z : Type} [AddCommGroup X] [Finite X] [AddCommGroup Y] [Finite Y]
  [AddCommGroup Z] [Finite Z] (f : ∀ i : ι, X →+ Y)
  {F G : BProbe L I (fun _ => Y)} (q : BProbe L I (fun _ => X))

theorem pull_interval_lift (hfg : F ≤ G) (hf : F.pull f = ⊥)
    (hc : (G.pull f).cap = G.cap - F.cap) (hq : q ≤ G.pull f) :
    ∃ Q : BProbe L I (fun _ => Y), F ≤ Q ∧ Q ≤ G ∧ Q.pull f = q ∧ Q.cap = F.cap + q.cap ∧
      ∀ A : BProbe L I (fun _ => Y), A ≤ G → q ≤ A.pull f → Q ≤ F ⊔ A := by
  have h₀ : F.pull f ≤ q := hf.trans_le bot_le
  obtain ⟨R,hR,hR',hr⟩ := Probe.exists_pull_interval f F.raw G.raw (P:=q.raw)
    (a:=0) hfg h₀ hq
  let Q : BProbe L I (fun _ => Y) := ⟨R,F.floor.trans hR,bd_of_le (P:=G) hR'⟩
  have h₁ : F ≤ Q := hR
  have h₂ : Q ≤ G := hR'
  have h₃ : Q.pull f = q := raw_injective hr
  have cap (B : BProbe L I (fun _ => Y)) (hB : F ≤ B) (hB' : B ≤ G) :
      B.cap = F.cap + (B.pull f).cap := by
    have hu := pull_loss_mono f hB
    have hv := pull_loss_mono f hB'
    rw [hf,cap_bot] at hu
    rw [hc] at hv
    linarith only [hu,hv]
  refine ⟨Q,h₁,h₂,h₃,by rw [cap Q h₁ h₂,h₃],fun A ha hp => ?_⟩
  have hm := sup_le hfg ha
  have h := cap (Q ⊔ (F ⊔ A)) (le_sup_of_le_right le_sup_left) (sup_le h₂ hm)
  rw [pull_sup,h₃,pull_sup,hf,bot_sup_eq,sup_eq_right.mpr hp] at h
  have h' := cap (F ⊔ A) le_sup_left hm
  rw [pull_sup,hf,bot_sup_eq] at h'
  exact sup_eq_right.mp (eq_of_cap_le le_sup_right (h.trans h'.symm).le).symm

variable {t : ℝ}

theorem tap_pull_inj (ht : 0 ≤ t) (hi : ∀ i, Function.Injective (f i)) :
    (tap t : BProbe L I (fun _ => Y)).pull f = (tap t : BProbe L I (fun _ => X)) := by
  refine le_antisymm ((le_tap ht).mpr ((ceil_tap ht).pull ht _)) ?_
  refine BProbe.le_iff.mpr fun W x hx => ?_
  have h := (BProbe.has_pull.mp hx).2
  rw [raw_tap ht] at h ⊢
  have e := World.has_tap.mp h
  let g := fun i => Function.invFun (f i)
  have hh := World.has_tap.mpr ⟨e.1.map g,e.2.map g⟩
  exact hh.congr (.of_forall fun i => funext fun _ => Function.leftInverse_invFun (hi i) _)

theorem prefix_lift (π : ∀ i : ι, Y →+ Z) (ht : 0 ≤ t)
    (hi : ∀ i, Function.Injective (f i)) (hs : ∀ i, Function.Surjective (π i))
    (hz : ∀ i x, π i (f i x) = 0) (hc : Nat.card Y = Nat.card X * Nat.card Z)
    (hq : q.Ceil t) :
    let prefixTap := (tap t : BProbe L I (fun _ => Z)).pull π
    ∃ Q : BProbe L I (fun _ => Y), prefixTap ≤ Q ∧ Q.Ceil t ∧ Q.pull f = q ∧
      Q.cap = t * Real.log (Nat.card Z) + q.cap ∧
      ∀ A : BProbe L I (fun _ => Y), A.Ceil t → q ≤ A.pull f → Q ≤ prefixTap ⊔ A := by
  intro F
  let G : BProbe L I (fun _ => Y) := tap t
  have hg : G.pull f = tap t := tap_pull_inj f ht hi
  have hf : F.pull f = ⊥ := by
    rw [show F = (tap t : BProbe L I (fun _ => Z)).pull π from rfl,pull_pull]
    have he : (fun i => (π i).comp (f i)) = (0 : ∀ i : ι, X →+ Z) :=
      funext fun i => AddMonoidHom.ext (hz i)
    rw [he,pull_zero]
  have hfc : F.cap = t * Real.log (Nat.card Z) := by
    unfold F
    rw [cap_pull _ _ (.of_forall hs),cap_tap ht]
  have hc' : (G.pull f).cap = G.cap - F.cap := by
    rw [hg,cap_tap ht,hfc,show G = tap t from rfl,cap_tap ht,hc,Nat.cast_mul,
      Real.log_mul (by exact_mod_cast Nat.card_pos.ne') (by exact_mod_cast Nat.card_pos.ne')]
    ring
  obtain ⟨Q,hQ,hQ',he,he',hb⟩ := pull_interval_lift f q
    ((le_tap ht).mpr ((ceil_tap ht).pull ht π)) hf hc' (hg.symm ▸ (le_tap ht).mpr hq)
  rw [hfc] at he'
  exact ⟨Q,hQ,(le_tap ht).mp hQ',he,he',fun A h => hb A ((le_tap ht).mpr h)⟩

end
end Erdos137.Price
#print axioms Erdos137.Price.prefix_lift
