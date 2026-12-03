sig class {
	has: set student
}
sig student {}

fact {
//	all s:student | one c:class |
	not some s:student | some c1,c2:class | 
		(c1 != c2) and ( s in c1.has) and ( s in c2.has)

	all c:class | #c.has >0

	not some s:student | all c:class | s not in c.has
 
}
