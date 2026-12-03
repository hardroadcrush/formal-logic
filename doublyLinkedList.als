//doubly linked list

sig node {
nextNode: lone node, 
prevNode: lone node, 
value: Int
}
one sig head extends node {} {no prevNode}
one sig last extends node {} {no nextNode}
fact connectedForward {
	node in head.*nextNode
}
fact connectedBackward {
	node in last.*prevNode
}
fact acyclicForward {
	all d: node | d not in d.^nextNode
}
fact acyclicBackward {
	all d: node | d not in d.^prevNode
}
pred show{}
run show for 8
