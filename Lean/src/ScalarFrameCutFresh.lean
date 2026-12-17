import ScalarFrameFreshPrefix
import OAI.NumberTheory.Beal.SectorTap.Exact

/- Sector version of the fresh-sum comparison. The measured old
coordinate is only typed on c.I; the independent tile lies on c.J. -/
namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {Y Z X : Type} [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
  [Finite X] [AddCommGroup X]
  {K : Type} [Field K] [NumberField K]
  {A : Env Y} {c : Cut} {h d : ℝ}

def sectorPad (U : Read L (fun _ => A)) (c : Cut) (d h : ℝ)
    (a : Y → 𝓞 K) (b : Z → 𝓞 K) : Read L (fun _ => A.prod (Env.atom c.J Z)) :=
  U.prod (Read.tap (up d) (fun _ => id)) ⊔ Read.tapMod c h 0 (fun w => a w.1 + b w.2)

omit [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z] [NumberField K] in
theorem typed_mix {a : Y → 𝓞 K} (ha : A.Typed c.I a) (b : Z → 𝓞 K) :
    (A.prod (Env.atom c.J Z)).Typed c.I (fun w => a w.1 + b w.2) :=
  fun _ _ e => congrArg₂ (· + ·) (ha e.1) (congrArg b (e.2 c.le))

theorem take_back {W : World L} (Q : BProbe L c.J (fun _ => X))
    {x : W.Val (fun _ => X)}
    (hs : W.Supplies c Q x) (ht : W.Typed c.J x) : W.Has Q.raw x := by
  have h := World.has_res (x:=x) (P:=Q.raw.focus c.I 0) c.le
  rw [Probe.res_focus _ _ c.le] at h
  exact h.mpr ⟨ht,hs⟩

theorem multiples {W : World L} (Q : BProbe L c.J (fun _ => X))
    {x : W.Val (fun _ => X)} (hx : W.Supplies c Q x) (n : ℕ) :
    W.Supplies c Q (n • x) := by
  induction n with
  | zero => rw [zero_smul]; exact World.has_zero
  | succ n ih => rw [succ_nsmul]; exact ih.add hx

variable [Fact (¬ CountableInterFilter u.toFilter)]

theorem recover_sector (U : Read L (fun _ => A)) (c : Cut) (d h : ℝ)
    (a : Y → 𝓞 K) (b : Z → 𝓞 K) (ha : A.Typed c.I a) :
    (U ⊔ Read.tapMod c h 0 a).left (fun _ => Env.atom c.J Z) ≤
      sectorPad U c d h a b ⊔ (Read.tap (up h) (fun _ => id)).right (fun _ => A) := by
  refine Read.le_iff.mpr fun W z hz => World.sees_left.mpr ⟨hz.assigns,?_⟩
  rw [sectorPad,World.sees_sup,World.sees_sup,World.sees_prod,
    World.sees_tapMod (typed_mix ha b),World.sees_right,World.sees_tap (a:=up h)] at hz
  refine World.sees_sup.mpr ⟨hz.1.1.1,World.sees_tapMod_of ha hz.1.1.1.assigns ?_⟩
  have ht := (World.assigns_atom.mp hz.2.2.1).1.map (fun _ => b)
  have he := hz.1.2.2.sub (World.hasTapMod_of_at (ht.mono c.le)
    (hz.2.2.1.zero.map _) (hz.2.2.2.map _) (fun _ _ => by simp))
  simpa only [Pi.sub_def,add_sub_cancel_right] using he

theorem extract_sector (U : Read L (fun _ => A)) (a : Y → 𝓞 K) (b : Z → 𝓞 K)
    (Q : BProbe L c.J (fun _ => X)) (r : 𝓞 K →+ X)
    (ha : A.Typed c.I a) (hq : Q.Ceil h)
    {k : ℕ} (hk : k.Coprime (Nat.card X))
    (hold : ∀ W : World L, ∀ x, W.Sees U x → W.Supplies c Q (fun i w => r (a (x i w)))) :
    ((Read.tap (up d) (fun _ => id) ⊔ Q.read (fun _ w => r (b w))).right (fun _ => A)) ≤
      sectorPad U c d h a (fun w => k • b w) := by
  refine Read.le_iff.mpr fun W x hx => World.sees_right.mpr ⟨hx.assigns,?_⟩
  rw [sectorPad,World.sees_sup,World.sees_prod,World.sees_tapMod (typed_mix ha (fun w => k • b w))] at hx
  refine World.sees_sup.mpr ⟨hx.1.2,sees_read.mpr ⟨hx.1.2.assigns,?_⟩⟩
  obtain ⟨n,hn⟩ := undo hk
  refine take_back Q ?_ ((World.assigns_atom.mp hx.1.2.assigns).1.map (fun _ w => r (b w)))
  have hm := (hx.2.2.send_exact (fun _ => r)).mono (Probe.focus_mono c.le hq)
  have h' := multiples Q (c:=c) (W:=W)
    (World.Has.sub hm (hold W _ hx.1.1)) n
  have he : n • ((fun i w => r (a (x i w).1 + k • b (x i w).2)) -
      (fun i w => r (a (x i w).1)) : W.Val (fun _ => X)) =
      (fun i w => r (b (x i w).2)) := by
    funext i w
    simp only [Pi.smul_apply,Pi.sub_apply,map_add,map_nsmul,add_sub_cancel_left,hn]
  rw [← he]
  exact h'

end
end Erdos137.Scalar.Frame.Cold
