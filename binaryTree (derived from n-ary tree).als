//binary tree derived from n-ary tree
//means no need to specify leftnode and rightnode

sig node {
	nextNode: set node
}

one sig root extends node {}

fact {
	//all nodes except root has one parent
	all k:node-root | one r:node | k in r.nextNode

	//no cycles
	all r:node | r not in r.^nextNode

	//no node has root in it's next
	no k:node | root in k.nextNode

	//all nodes have at max two children
	all k:node | #k.nextNode <=2

}

run {} for 15
