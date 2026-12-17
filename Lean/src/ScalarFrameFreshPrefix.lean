import ScalarFrameFresh

namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {Y Z X V : Type} [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
  [Finite X] [AddCommGroup X] [AddCommGroup V]
  {A : Env Y} {I : Sector} {h d : ℝ}

theorem mod_action (n : ℕ) (x : X) : (n % Nat.card X) • x = n • x := by
  calc
    _ = (n % Nat.card X + Nat.card X * (n / Nat.card X)) • x := by
      rw [add_smul,mul_comm (Nat.card X),mul_smul,card_nsmul_eq_zero',smul_zero,add_zero]
    _ = _ := by rw [Nat.mod_add_div]

theorem undo {k : ℕ} (hk : k.Coprime (Nat.card X)) :
    ∃ n : ℕ, ∀ x : X, n • (k • x) = x := by
  obtain ⟨n,_,he⟩ := Nat.exists_mul_mod_eq_of_coprime 1 hk Nat.card_pos.ne'
  refine ⟨n,fun x => ?_⟩
  rw [← mul_smul,mul_comm,← mod_action,he,mod_action,one_smul]

theorem n_has {W : World L} {x : W.Val (fun _ => X)}
    {Q : BProbe L I (fun _ => X)} (hx : W.Has Q.raw x) (n : ℕ) :
    W.Has Q.raw (n • x) := by
  induction n with
  | zero => rw [zero_smul]; exact World.has_zero
  | succ n ih => rw [succ_nsmul]; exact ih.add hx

theorem prefix_lower (U : Read L (fun _ => A)) (a : Y → V) (b : Z → V)
    (Q : BProbe L I (fun _ => X)) (r : V →+ X)
    (ha : A.Typed I a) (hq : Q.Ceil h)
    {k : ℕ} (hk : k.Coprime (Nat.card X))
    (hold : ∀ W : World L, ∀ x, W.Sees U x → W.Has Q.raw (fun i w => r (a (x i w))))
    {price : ℝ}
    (hp : (Read.tap (up d) (fun _ => id) : Read L (fun _ => Env.atom I Z)).cost +
      scale u I price ≤ (Read.tap (up d) (fun _ => id) ⊔ Q.read (fun _ w => r (b w))).cost) :
    (U ⊔ Read.tap (up h) (fun _ => a)).cost - U.cost + scale u I price ≤
      (pad U I d h a (fun w => k • b w)).cost -
        (U.prod (Read.tap (up d) (fun _ => id) :
          Read L (fun _ => Env.atom I Z))).cost := by
  obtain ⟨n,hn⟩ := undo hk
  refine fresh_lower U a _ Q (fun v => n • r v) _ ha hq ?_ ?_ hp
  · intro v w
    rw [map_add,map_nsmul,smul_add,hn,add_sub_cancel_left]
  intro W x hx
  exact n_has (Q:=Q) (hold W x hx) n

end
end Erdos137.Scalar.Frame.Cold
