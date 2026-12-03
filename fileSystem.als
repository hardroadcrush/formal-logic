sig FSobject {  parent : lone Dir }
sig Dir extends FSobject {
	contents : set FSobject
} 
sig File extends FSobject {} 
one sig root extends Dir {} {no parent}

fact connectedness {
	all n:FSobject | n in root.*contents
}

fact typeRestriction {
FSobject = File+Dir
}

fact acyclic {
	all n:FSobject | n not in n.^contents
}

fact parentContentRelationship {
	//parent has child in it's contents
	all n:FSobject | some d:Dir |
 		n not in root implies n in d.contents and d in n.parent
	
	//only one dir has something in it's contents
	all n:FSobject | all d:Dir | n in d.contents implies 
						n not in {Dir -d}.contents
}

//assert wrong {

//}
//check wrong for 7

run {} for 7
/*
assert nothing {}
assert ynothing {}
check nothing for 5
check ynothing for 71
*/
