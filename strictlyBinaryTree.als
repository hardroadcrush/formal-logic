//strictly binary tree property:
//a binary tree in which every node has either 
//0 or 2 children

sig node {
	left: lone node,
	right: lone node
}

one sig root extends node{}

fact {
	//no cycles
	no k:node | k in k.^(left+right)

	//no node has root as it's next
	no r:node | {r.left =root} or {r.right =root}

	//left and right subtrees are disjoint
	no r:node | some k:r.right.*(left+right) |
		k in r.left.*(left+right)

	//all non-root nodes have exactly one parent
	all l:node-root | one k:node |
		{l in k.left} or {l in k.right}

	//all nodes have either zero or two children
	all k:node | #k.left = #k.right

}




run {} for exactly 15 node
