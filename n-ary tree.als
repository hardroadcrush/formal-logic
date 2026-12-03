//n-ary tree special property:
//any node may have any number of children
sig node {
	nextNode : set node
}

one sig root extends node {}

fact {
	//all non-root nodes have one parent
	all k:node-root | one r:node | 
		{k in r.nextNode}
	//no cycles
	no r:node | r in r.^nextNode

	//no node has root in it's next
	no k:node | root in k.nextNode
}
assert disjointSubtrees {
	//all subtrees are disjoint
	all k:node | all r,j:k.nextNode |
		{r!=j} implies {
			no p:r.*nextNode { p in j.*nextNode }
		}	
}

//run {} for exactly 7 node
check disjointSubtrees for exactly 7 node
