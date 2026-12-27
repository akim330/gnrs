import Proofs.Combinatorics.GNRSStripWall

/-!
# Local no-cross strips in an arbitrary host

A protected local strip has a disk patch after an allowed
compression in the whole society. All vertices outside the
window and all old terminals of the window are retained. This
uses no robustness assumption on the graph after apex deletion.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Ear Set

variable {V I : Type*} {G H : SimpleGraph V} {S D K A T P Q : Set V}
    {d : Corners V} {B : I → Set V} {x y : V}
    {L X Y : List V} {F : Set (List V)}

lemma change_line (p : Line H x y L) (sub : nodes L ⊆ T)
    (same : ∀ u ∈ T, ∀ v ∈ T, G.Adj u v ↔ H.Adj u v) : Line G x y L :=
  {p with chain := p.chain.imp_of_mem_imp (fun u v hu hv => (same u (sub hu) v (sub hv)).mpr)}

/-- The cyclic crossing test and four-attachment condition are
unchanged when only the graph outside the patch is changed. -/
lemma change_frame (f : Frame H T L)
    (same : ∀ u ∈ T, ∀ v ∈ T, G.Adj u v ↔ H.Adj u v) : Frame G T L := by
  refine ⟨f.nd,f.inside,?_,?_⟩
  · rintro a b c d order ⟨A,B,sa,sb,ca,cb,rest⟩
    exact f.clear order ⟨A,B,sa,sb,
      ca.mono (fun x y e => (same x (sa x.property) y (sa y.property)).mp e),
      cb.mono (fun x y e => (same x (sb x.property) y (sb y.property)).mp e),rest⟩
  intro A sub nonempty
  have eq : ports G (T \ A) A = ports H (T \ A) A := by
    ext u
    constructor
    · rintro ⟨m,v,t,e⟩
      exact ⟨m,v,t,(same u m.1 v (sub t).1).mp e⟩
    rintro ⟨m,v,t,e⟩
    exact ⟨m,v,t,(same u m.1 v (sub t).1).mpr e⟩
  rw [eq]
  exact f.robust A sub nonempty

lemma Transfer.carve (t : Transfer G S D K T A)
    (c : Carve (torso G (D \ K)) K d T X Y F) :
    Carve (torso G (S \ A)) A d T X Y F := by
  have same (x) (hx : x ∈ T) (y) (hy : y ∈ T) :
      (torso G (S \ A)).Adj x y ↔ (torso G (D \ K)).Adj x y :=
    (t.same x hx y (t.keeps (c.sub hy))).trans (and_iff_right (c.sub hy))
  refine ⟨c.sub.trans t.keeps,agree_patch c.patch same,c.meet,?_,
    change_line c.right (fun _ h => c.stays (.inr (.inl h))) same,
    change_line c.left (fun _ h => c.stays (.inr (.inr h))) same,change_frame c.frame same⟩
  intro x hx y hy e
  obtain ⟨ky,adj⟩ := (t.same x hx y hy.1).mp e
  exact c.exit x hx y ⟨ky,hy.2⟩ adj

/-- A compressed patch, including the relationship between the
local, retained, and ambient vertex sets. -/
structure Piece (G : SimpleGraph V) (S D : Set V) (d : Corners V)
    (A T : Set V) (X Y : List V) (F : Set (List V)) : Prop where
  out : S \ D ⊆ A
  rim : nodes d.rim ⊆ A
  inside : A ⊆ S
  small : Small G S A
  within : T ⊆ D
  disk : Carve (torso G (S \ A)) A d T X Y F

theorem Wall.piece [Finite V] (w : Wall G D d B P Q) (sub : D ⊆ S)
    (inside : nodes d.rim ⊆ D) (nd : d.rim.Nodup) (clear : Clear G D d.rim)
    (safe : Safe G S D d.seams B) : ∃ A T X Y F, Piece G S D d A T X Y F := by
  obtain ⟨K,rim,ks,small,robust,quiet⟩ := clear.compress inside
  have f : Frame (torso G (D \ K)) K d.rim := ⟨nd,rim,quiet,robust⟩
  obtain ⟨L,R,s,off⟩ := (w.seeds rim).slices f
  obtain ⟨X,Y,F,c⟩ := s.carve
  have z := (c.near (B := fun i => B i ∩ K) off).trans (zone_lift ks small (w.full rim))
  obtain ⟨A,t⟩ := transfer safe sub ks small w.inside w.arms (w.hit rim) z
  exact ⟨A,_,X,Y,F,t.keeps_out,rim.trans t.keeps,t.inside,t.small,
    c.sub.trans ks,t.carve c⟩

#print axioms change_line
#print axioms change_frame
#print axioms Transfer.carve
#print axioms Piece
#print axioms Wall.piece
end GNRS.Strip
