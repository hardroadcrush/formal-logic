sig node {
	next:set node 
}
fact {
	no k:node | k in k.next
	//no k,r:node | k=r.next and r=k.next
	all k:node | all r:k.next | k in r.next
}

assert difftSuccessor {
	all p:node | all j:p.next | all r:p.next | r not in j.next
}

check difftSuccessor for 5

