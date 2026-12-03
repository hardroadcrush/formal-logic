//i tried to give nullNode but now it seems a bit silly
//if infinite possible children are there,
//how many null nodes will there be?

//n-ary tree special property:
//any node may have any number of children
sig node {
	nextNode : some node+nullNode
}
sig nullNode {}
one sig root extends node {}

fact {
	//all non-root nodes have one parent
	all k:node-root | one r:node | 
		{k in r.nextNode}
	//no cycles
	no r:node | r in r.^nextNode

	//no node has root in it's next
	no k:node | root in k.nextNode
	
	//all subtrees are disjoint
	all k:node | all r,j:k.nextNode |
		{r!=j} implies {
			no p:r.*nextNode { p in j.*nextNode }
		}	

}

run {} for 30 but exactly 7 node

