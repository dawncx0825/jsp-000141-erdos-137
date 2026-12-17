import ScalarLeaves

/- §9.6 with b=a. The domain is built from scalar inputs (split_schedule
and level_zero). All maps, all auxiliary bases and the entire flag are
chosen just once, even for slots with unrelated marked lines. -/
namespace Erdos137.Scalar.Setting
open Module Submodule Matrix LinearMap
noncomputable section
variable {K S J : Type} [Field K] [DecidableEq J] [Fintype J] (B : Setting K S J)

theorem interlace (r w : ℕ)
    (A : S → Matrix (Fin 2) (Fin 2) K) (ha : ∀ s, (A s).det ≠ 0)
    (hu : ∀ s, ∃ u : K, ∀ j, A s 0 j = u*B.A (B.tag s) 0 j) :
    let N := r*w
    let d := 1+r*(2*Fintype.card J)
    let C := B.complete r w
    let I := Fin (2*N+1)
    ∃ (l : ℕ) (F : ℕ → Submodule K C.U) (f : ℕ → C.U →ₗ[K] Space K N)
      (q : S → ℕ → I → ℕ) (v : S → ℕ → I → Space K N) (y : S → ℕ → I → C.U),
      l < d ∧ F 0 = ⊥ ∧ F d = ⊤ ∧
      (∀ j < d, (∀ x, ∃ z ∈ F (j+1), f j z = x) ∧ F (j+1) ⊓ ker (f j) = F j) ∧
      (∀ s, v s l = rho (2*N) (A s) ∧ ∀ i, (q s l i : ℝ) =
        order (2*N) (B.t s) (B.a s) i.val) ∧
      (∀ j < d, j ≠ l → ∃ c : J, ∀ s, v s j = rho (2*N) (B.A c) ∧
        ∀ i, q s j i ≤ 4*N*B.t s) ∧
      (∀ s, ∀ j < d, ∀ i, y s j i ∈ C.input (s,q s j i) ∧
        y s j i ∈ F (j+1) ∧ f j (y s j i) = v s j i) ∧
      ∀ s m, let u : (Σ j : Fin d, {i : I // m ≤ q s j.val i}) → C.U :=
          fun a => y s a.1.val a.2.val
        span K (Set.range u) = C.input (s,m) ∧ LinearIndependent K u := by
  intro N d C I
  obtain ⟨xs,ys,hp,hlen,hg⟩ := B.presentation r w
  let ts := xs ++ (B.levels N N N) :: ys
  have hd : ts.length = d := by
    unfold ts d
    rw [List.length_append,List.length_cons,← hlen]
    omega
  have hv (j : ℕ) : ∃ (q : S → I → ℕ) (v : S → I → Space K N), j < ts.length →
      (∀ s, Adapted (fun m => leafAt ts j (s,m)) (q s) (v s)) ∧
      (j = ys.length → ∀ s, v s = rho (2*N) (A s) ∧
        ∀ i, (q s i : ℝ) = order (2*N) (B.t s) (B.a s) i.val) ∧
      (j ≠ ys.length → ∃ c : J, ∀ s, v s = rho (2*N) (B.A c) ∧
        ∀ i, q s i ≤ 4*N*B.t s) := by
    by_cases hj : j < ts.length
    · by_cases h : j = ys.length
      · subst j
        refine ⟨fun s => clipped N (B.t s) (B.a s) N N,fun s => rho (2*N) (A s),
          fun _ => ⟨?_,?_,fun he => (he rfl).elim⟩⟩
        · intro s
          unfold ts
          rw [leaf_center]
          obtain ⟨a,he⟩ := hu s
          exact (B.leading N s _ (ha s) a he).1
        · intro _ s
          exact ⟨rfl,clipped_final N _ _ (B.cap s)⟩
      · obtain ⟨c,q,hq,hb⟩ := hg _ (leaf_side xs ys _ j hj h)
        exact ⟨q,fun _ => rho (2*N) (B.A c),fun _ =>
          ⟨hb,fun he => (h he).elim,fun _ => ⟨c,fun s => ⟨rfl,hq s⟩⟩⟩⟩
    · exact ⟨0,0,fun h => (hj h).elim⟩
  choose q v hv using hv
  obtain ⟨F,f,h0,ht,hf,hl⟩ := hp.common
  have hy (s : S) := hl s (B.input_antitone r w s) I (fun j => q j s)
    (fun j => v j s) (fun j hj => (hv j hj).1 s)
  choose y hy using hy
  rw [← hd]
  have hc : ys.length < ts.length := by simp [ts]; omega
  exact ⟨ys.length,F,f,fun s j => q j s,fun s j => v j s,y,hc,h0,ht,hf,
    (hv _ hc).2.1 rfl,fun j hj => (hv j hj).2.2,fun s => (hy s).1,fun s => (hy s).2⟩

end
end Erdos137.Scalar.Setting
