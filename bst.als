//binary search tree
sig node {
	leftNode: lone node, rightNode: lone node, value: lone Int
}
one sig head extends node {} 
sig nullNode extends node{} {no leftNode && no rightNode && no value}
fact connected {
	all n:node | n in head.*(leftNode+rightNode)
}
fact acyclic {
	no d: node | d in d.^(leftNode+rightNode)
}
fact childOfOnlyOneParent {
	no d:node |(d not in nullNode) && d in  head.rightNode.*(leftNode+rightNode) && 
					d in head.leftNode.*(leftNode+rightNode) 
}


fact value {
	all d:node | ( d not in nullNode implies
					((d.leftNode not in nullNode) implies
					(d.leftNode.value < d.value)) && 
					((d.rightNode not in nullNode) implies
					(d.rightNode.value > d.value)) 
				)
}

fact {
	all d:node | (d not in nullNode) implies
					( 
						(d.leftNode in node)&&
						(d.rightNode in node) &&
						(d.value in Int)
					)
}	

