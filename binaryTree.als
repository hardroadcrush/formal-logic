sig node {
	left: lone node, 
	right: lone node
}
one sig root extends node {}
fact {
	//all non-root nodes are connected to another node
	all k:node-root | one r:node |
		{k in r.left} or {k in r.right}
	
	//no cycles
	no k:node | k in k.^(left+right)

	//no node has root as next
	no k:node |
		 {k.left= root} or {k.right = root}

	//left and right subtrees are disjoint
	all r:node |
		no p:{r.left.*(left+right)}| p in 
				{r.right.*(left+right)}

}

run {} for exactly 15 node
