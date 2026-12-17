import ScalarFramePriorFull
namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter
open scoped Classical BigOperators
noncomputable section
variable {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] {A : Env X}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}

open Profile Real
variable {Q I : Type} [AddCommGroup Q] [Finite Q] [Fintype I]
  {J : Sector} {x : X → I → 𝓞 K} (hx : A.Typed J x) {d T : ℝ} {m : ℕ}

def tray (m : ℕ) (d : ℝ) : Test K A :=
  ∑ i, Test.tap ⟨.full J,(fun z => x z i),hx.post (fun g => g i),m⟩ d

theorem sees_tray {W : World L.series} {z : W.Val (fun _ => X)}
    (hz : W.Sees ((tray hx m d).read L) z) (j : I) :
    W.HasTapMod (.full J) d m (fun i w => x (z i w) j) := by
  simp only [tray,Test.read_sum,World.sees_finset_sup,Test.read_tap,Tap.sees_read] at hz
  exact (hz.2 j (mem_univ j)).2

omit [AddCommGroup Q] [Finite Q] in
theorem literal_le (f : (I → 𝓞 K) → Q) :
    Read.tap (up d) (fun _ => f ∘ x) ≤ (tray hx 0 d).read L := by
  refine Read.le_iff.mpr fun W z hz => World.sees_tap.mpr ⟨hz.assigns,?_⟩
  have hm : W.At (up d) (fun i w => x (z i w)) := World.at_pi.mpr fun j =>
    (sees_tray hx hz j).at_exact (sees_tray hx hz j).typed
  exact hm.map (fun _ => f)

theorem prefix_le [NeZero m] :
    Read.tap (up T) (fun _ z i => modO m (x z i)) ≤ (tray hx m T).read L := by
  refine Read.le_iff.mpr fun W z hz => World.sees_tap.mpr ⟨hz.assigns,?_⟩
  exact World.at_pi.mpr fun j => (sees_tray hx hz j).at_mod (sees_tray hx hz j).typed

theorem calibrated [Profiles] [NeZero m] (B : WindowPrice.System K)
    (f : (I → 𝓞 K) → Q) (φ : Q →+ (I → ModO K m))
    (hp : Function.Surjective φ) (he : ∀ z i, φ (f z) i = modO m (z i))
    (hd : d ≤ T) (V S : Test K A)
    (hs : ∀ L : ScaledModel B.v₀ 0, S.read L ≤ V.read L ⊔ Read.tap (up T) (fun _ => f ∘ x))
    {b : ℝ} (ha : b + J.mass*T*log (Nat.card Q) ≤ B.C.cost S) :
    b + J.mass * (d*log (Nat.card Q) + (T-d)*log (Nat.card (I → ModO K m))) ≤
      B.C.cost (V + tray hx 0 d + tray hx m T) := by
  refine full B φ hp (hx.post f) hd (V:=V) ?_ ?_ ?_ hs ha
  · exact le_trans le_self_add le_self_add
  · intro L
    rw [Test.read_add,Test.read_add]
    exact (literal_le hx f).trans (le_sup_right.trans le_sup_left)
  intro L
  have hφ : φ ∘ (f ∘ x) = fun z i => modO m (x z i) := funext fun z => funext (he (x z))
  rw [Test.read_add,hφ]
  exact (prefix_le hx).trans le_sup_right

end
end Erdos137.Scalar.Frame.Cold.Prior
