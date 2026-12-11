import Research.Proofs.A0031.Direct
import Research.Proofs.Lead.LevelGeometry
import Research.Proofs.Lead.TripleCode
import Research.Proofs.Lead.CompactZero
import Research.Question
namespace Research.Compact.Nested
open Lead Triple
abbrev Cuts (G : Graph n) := Triple n → Cut G
abbrev walls {G : Graph n} (L : Cuts G) := fun a => (L a).wall
/-- Possible origin of a message. Center and radius are existential decoder choices, not sent. -/
structure Origin {G : Graph n} (L : Cuts G) where
  small : Sample n
  a : Triple n
  U : VertexSet n
  O : VertexSet n
  valid : Good small (walls L) a U O
  c : Fin n
  r : Int
  left : (L a).left c
  inner : Subset (core (L a) O U) (Ball G c r)
  avoid : ∀ y,small.neg y → ¬Ball G c r y
noncomputable def Origin.msg {G : Graph n} {L : Cuts G} (p : Origin L) (q : Nat) : Msg n :=
  (p.small,Triple.wire q p.small (walls L) p.a p.U p.O)

theorem scheme {n t} (base : Fin n) (G : Graph n) (tw : TreewidthAtMost G t) :
    Nonempty (ProperCompression n G (4*(t+1)+3) (3*(t+4)+2*(t+1))) := by
  classical
  let q := t+1
  obtain ⟨L,loc⟩ := A0031.three_anchor_locator G tw
  apply of_fibers base (fun p : Origin L => p.msg q) (fun p => Ball G p.c p.r) (fun p => ⟨_,_,fun _ => Iff.rfl⟩)
  intro s ⟨B,⟨c,r,e⟩,hb⟩ ⟨x,hx⟩
  have ident : B = Ball G c r := funext fun y => propext (e y)
  subst B
  obtain ⟨a,ha,hl,hr,hw⟩ := loc (supp s) c ⟨x,Or.inl hx⟩
  let S := L a
  obtain ⟨O,f,occ,fp,lower,upper⟩ := positive hb hl (fun y hp => hr y (Or.inl hp))
  obtain ⟨g,gn,close⟩ := negatives S s c
  let U x := ∃ w,O w ∧ f w=x
  let V x := ∃ w,Needs S s w ∧ g w=x
  have up : Subset U s.pos := by rintro _ ⟨w,z,rfl⟩; exact fp w z
  have vn : Subset V s.neg := by rintro _ ⟨w,z,rfl⟩; exact gn w z
  let al := (List.finRange 3).map a
  let m : Sample n := ⟨fun y => U y ∨ y ∈ al ∧ s.pos y,fun y => V y ∨ y ∈ al ∧ s.neg y,by
    rintro y ⟨p,n⟩; exact s.disjoint y ⟨p.elim (up y) And.right,n.elim (vn y) And.right⟩⟩
  have ret : Subsample s m := ⟨fun y z => z.elim (up y) And.right,fun y z => z.elim (vn y) And.right⟩
  have good : Good m (walls L) a U O := by
    refine ⟨?_,fun _ z => Or.inl z,?_,occ⟩
    · intro i; have mem : a i ∈ al := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
      exact (ha i).imp (fun z => Or.inr ⟨mem,z⟩) (fun z => Or.inr ⟨mem,z⟩)
    · intro y pos no; apply pos.resolve_right; rintro ⟨mem,_⟩
      obtain ⟨i,_,ey⟩ := List.mem_map.mp mem; exact no i ey
  let ws := elems S.wall
  have cap := card_cover (supp m) (al ++ ws.map f ++ ws.map g) (by
    rintro y ((⟨w,z,rfl⟩|⟨h,_⟩)|(⟨w,⟨k,p,hp,hit⟩,rfl⟩|⟨h,_⟩))
    · simp [ws]; exact Or.inr (Or.inl ⟨w,occ w z,rfl⟩)
    · simp [h]
    · simp [ws]; exact Or.inr (Or.inr ⟨w,hit.1,rfl⟩)
    · simp [h])
  have len : ws.length = setCard (L a).wall := rfl
  simp only [al,List.length_append,List.length_map,List.length_finRange,len] at cap
  have sz : sampleSize m ≤ 4*q+3 := by change setCard (supp m) ≤ _; dsimp [q]; omega
  let p : Origin L := ⟨m,a,U,O,good,c,r,hl,upper,fun y z => hb.2 y (ret.2 y z)⟩
  refine ⟨p,⟨_,good.anchors 0⟩,ret,sz,?_,?_⟩
  · change (Triple.wire q ..).length ≤ _; rw [Triple.wire_length]; dsimp [q,walls,p]; omega
  · rintro ⟨m',a',U',O',good',c',r',hl',hi',av⟩ eq
    obtain ⟨eqm,eqw⟩ := Prod.mk.inj eq
    change m'=m at eqm; subst m'
    obtain ⟨rfl,rfl,rfl⟩ := Triple.wire_eq sz good' good eqw
    refine ⟨fun y hy => hi' y (lower y hy),excludes hl' (fun y z => hr y (Or.inr z)) ?_ av⟩
    intro w k y hy hit; exact ⟨g w,Or.inl ⟨w,⟨k,y,hy,hit⟩,rfl⟩,close w k y hy hit⟩

theorem proper_compression_15 (n t : Nat) (hn : 1 ≤ n) (G : Graph n) (tw : TreewidthAtMost G t) : HasProperCompression G (15*(t+1)) := by
  let base : Fin n := ⟨0,hn⟩
  cases t with
  | zero => exact ⟨1,0,by decide,width_zero base tw⟩
  | succ t => exact ⟨_,_,by omega,scheme base G tw⟩

theorem graph_ball_compression_15 : Question := ⟨15,by decide,proper_compression_15⟩
end Research.Compact.Nested