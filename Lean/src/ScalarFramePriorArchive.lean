import ScalarFramePriorTrack
namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets
open scoped Classical BigOperators
noncomputable section
variable {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] {A : Env X}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}

open Real Profile
variable {W : World L.series} {z : W.Val (fun _ => X)} {J : Sector}
  {x a : X → 𝓞 K} {D : Band} {t : ℝ}

variable {I : Type} [Fintype I] {Y : Type} [Finite Y] [Nonempty Y] {N : Env Y}

namespace Track
variable (u : I → Track K A) (q : ∀ i, (u i).Extension N)

def archive : Test K A := ∑ i, (u i).old
def refresh : Test K (A.prod N) := ∑ i, (q i).new
def surcharge (v : FinPlace K) (κ : ℝ) := ∑ i, (u i).loss v κ
def trimmed (L : ScaledModel v κ) := univ.sup (fun i => (u i).lowered L)

theorem restore [L.WindowLaws] :
    ((archive u).read L).UB (trimmed u L) (Asymptotic.const L.U (surcharge u v κ)) := by
  rw [archive,Test.read_sum,surcharge,map_sum]
  exact Read.ub_finset_sup fun i _ => (u i).back

theorem refresh_seen [L.WindowLaws] {w : W.Val (fun _ => X × Y)}
    (hh : ∀ i, (u i).height ≤ t) (hd : W.At (up t) (fun i z => (w i z).2))
    (hs : W.Sees ((refresh u q).read L) w) :
    W.Sees (trimmed u L) (fun i z => (w i z).1) := by
  rw [refresh,Test.read_sum,World.sees_finset_sup] at hs
  refine World.sees_finset_sup.mpr ⟨hs.1.map (.of_forall fun _ => Env.local_fst),?_⟩
  intro i hi
  exact (q i).seen (hs.2 i hi)
    ((hd.map (fun _ => (q i).patch)).cool (by simpa using hh i))
end Track

end
end Erdos137.Scalar.Frame.Cold.Prior
