import ScalarFrameOutputGroup
namespace Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Jets
open scoped Classical BigOperators
noncomputable section
variable {K X P S : Type} [Field K] [NumberField K]
  {n : ℕ} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {e h : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
  {d : ℕ} {T U : Finset P} {J : Sector}

variable [Finite X] [Nonempty X] {A : Env X} 
  {Q : Type} [Fintype Q] {x : Q → P → X → Vec K n} {H : Q → ℝ} {s : Finset Q}



variable {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y} {y : Q → P → Y → Vec K n}
  (F : Fleet A x e H weight I d T J univ) (G : Fleet B y e H weight I d T J univ)
  (C : Q → Circuit K P n e weight I d T J)
  (z : W.Val (fun _ => F.work.Y)) (z' : W.Val (fun _ => G.work.Y))


/-- The multiplier of a leaf may depend on the entire output word. -/
def vary (a : Q → 𝓞 K) (u : Q → Vec K n) := fun q => a q • u q

def OnRow (a : Q → 𝓞 K) (r : Query K (Q → Vec K n) J) : Prop :=
  ∃ q, ∀ u, r.g (vary a u) = a q * r.g u

def Decodes (a : Q → 𝓞 K) (r : Query K (Q → Vec K n) J) : Prop :=
  ∃ q, Allowed (a q) r.m ∧ ∀ u, r.g (vary a u) = a q * r.g u

set_option maxHeartbeats 450000 in
theorem scaled_vector (p : Q → P → 𝓞 K) (hF : Verified F C) (hG : Verified G C)
    (ht : ∀ q l i, A.Typed (I l i) (fun y => x q l y i))
    (ht' : ∀ q l i, B.Typed (I l i) (fun t => y q l t i))
    (hz : W.Sees (F.work.aux.read L) z) (hz' : W.Sees (G.work.aux.read L) z')
    (hh : ∀ q, 0 ≤ H q) (hu : ∀ q, h ≤ levelTop (H q) d)
    (hp : ∀ q, entered (q:=q) (p q) x y (W:=W) (fun i w => F.work.proj (z i w))
      (fun i w => G.work.proj (z' i w)) weight T (H q)) :
    W.At (up h) (fun i w => vector G (z' i w) - vary (fun q => ∏ l ∈ T, p q l) (vector F (z i w))) := by
  refine World.at_pi.mpr fun q => ?_
  have hd := collect F G C z z' (p q) hF hG ht ht' (by rw [Test.scale_one];exact hz)
    (by rw [Test.scale_one];exact hz') q (mem_univ q) (hh q) (hp q)
  exact hd.cool (by simpa using hu q)

variable {R : Type} [Fintype R] (r : R → Query K (Q → Vec K n) J)
  {u : X → Q → Vec K n} (hu : A.Typed J u) {w : Y → Q → Vec K n} (hw : B.Typed J w)

set_option maxHeartbeats 600000 in
theorem decoded_rows {z : W.Val (fun _ => X)} {z' : W.Val (fun _ => Y)}
    (ha : W.Assigns (fun _ => A) z) {α : Q → 𝓞 K}
    (hα : ∀ j, Decodes α (r j)) (ht : ∀ j, (r j).t ≤ h)
    (hd : W.At (up h) (fun i t => w (z' i t) - vary α (u (z i t))))
    (hs : W.Sees ((outputs r hw).read L) z') : W.Sees ((outputs r hu).read L) z := by
  refine (read_outputs r hu ha).mpr fun j => ?_
  obtain ⟨q,hq,he⟩ := hα j
  have hb : W.At (up h) (fun i t => (r j).g (w (z' i t)) - α q • (r j).g (u (z i t))) :=
    (hd.map (fun _ => (r j).g)).congr (.of_forall fun i => funext fun t => by
      simp only [map_sub,he,smul_eq_mul])
  refine tap_back (x:=fun i t => (r j).g (u (z i t))) (y:=fun i t => (r j).g (w (z' i t)))
    (c:=(r j).cut) (LinearMap.id : 𝓞 K →ₗ[𝓞 K] 𝓞 K) hq ?_ ?_ hb (ht j)
    ((read_outputs r hw hs.assigns).mp hs j)
  · exact (ha.typed (.of_forall fun _ => hu)).map (fun _ => (r j).g) |>.mono (r j).narrow
  exact ha.zero.map (fun _ z => (r j).g (u z))

end
end Erdos137.Scalar.Frame.Cold.Prior

#print axioms Erdos137.Scalar.Frame.Cold.Prior.scaled_vector
#print axioms Erdos137.Scalar.Frame.Cold.Prior.decoded_rows
